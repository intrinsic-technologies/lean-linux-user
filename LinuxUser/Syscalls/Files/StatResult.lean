import LinuxUser.FileMode
import LinuxUser.FileSystem.Resolve
import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.LookupStorageError
import LinuxUser.Syscalls.Files.PathCopyChoice
import LinuxUser.Syscalls.Memory.Range
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Files.StatResult

def structSize : Nat := 144

structure FoundFile where
  file : FileId
  metadata : FileMetadata

private def fileTypeBits : FileKind → BitVec 32
  | .regular => FileMode.S_IFREG
  | .directory => FileMode.S_IFDIR
  | .symbolicLink _ => FileMode.S_IFLNK
  | .device (.known .character _) => FileMode.S_IFCHR
  | .device (.known .block _) => FileMode.S_IFBLK
  | .device .unknown => 0

private def encodedRdev : FileKind → Nat
  | .device (.known _ number) => number.encode
  | .regular | .directory | .symbolicLink _ | .device .unknown => 0

private def word32 (value : Nat) : List UInt8 := littleEndianBytes value 4
private def word64 (value : Nat) : List UInt8 := littleEndianBytes value 8

structure UntrackedFields where
  size : BitVec 64
  blockSize : BitVec 64
  blocks : BitVec 64
  accessSeconds : BitVec 64
  accessNanoseconds : BitVec 64
  modificationSeconds : BitVec 64
  modificationNanoseconds : BitVec 64
  changeSeconds : BitVec 64
  changeNanoseconds : BitVec 64
  deriving DecidableEq

private def readWord : SysM (BitVec 64) := do
  match ← readAnswer with
  | .value value =>
    if value < 2 ^ 64 then return BitVec.ofNat 64 value
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

namespace UntrackedFields

def answersAfterSize (fields : UntrackedFields) : List Answer :=
  [fields.blockSize, fields.blocks, fields.accessSeconds, fields.accessNanoseconds,
    fields.modificationSeconds, fields.modificationNanoseconds,
    fields.changeSeconds, fields.changeNanoseconds].map fun value =>
      .value value.toNat

def readWithSize (size : BitVec 64) : SysM UntrackedFields := do
  return {
    size
    blockSize := ← readWord
    blocks := ← readWord
    accessSeconds := ← readWord
    accessNanoseconds := ← readWord
    modificationSeconds := ← readWord
    modificationNanoseconds := ← readWord
    changeSeconds := ← readWord
    changeNanoseconds := ← readWord }

end UntrackedFields

def size? (kernel : KernelData) (found : FoundFile) : Option Nat :=
  match found.metadata.kind with
  | .directory => none
  | .symbolicLink bytes => some bytes.length
  | .device _ => some 0
  | .regular => (kernel.fileSystem.contents.get? found.file).bind FileContents.size?

def sizeAllowed (kernel : KernelData) (found : FoundFile) (size : BitVec 64) : Bool :=
  match size? kernel found with
  | none => found.metadata.kind == .directory
  | some expected => size.toNat == expected

abbrev SizeAllowed (kernel : KernelData) (found : FoundFile) (size : BitVec 64) : Prop :=
  sizeAllowed kernel found size = true

structure Choice (kernel : KernelData) (found : FoundFile) (buffer : Nat)
    extends UntrackedFields where
  allowed : SizeAllowed kernel found size
  copied : Nat
  copiedBounded : copied ≤ min structSize (Memory.Range.taskSize - buffer)

namespace Choice

def toAnswers {kernel : KernelData} {found : FoundFile} {buffer : Nat}
    (choice : Choice kernel found buffer) : List Answer :=
  let fields := choice.toUntrackedFields.answersAfterSize ++ [.value choice.copied]
  if found.metadata.kind = .directory then .value choice.size.toNat :: fields else fields

def read (kernel : KernelData) (found : FoundFile) (buffer : Nat) :
    SysM (Choice kernel found buffer) := do
  kernel.hostFacts.fileIdentitiesMapped.requireHolds (.fileIdentities "stat")
  unless found.metadata.deviceInodeKnown do
    throw (.gap "stat of a file whose device and inode numbers are unknown")
  match found.metadata.fileSystemType with
  | none => throw (.gap "stat filesystem type is unknown")
  | some type =>
    unless type.properties.modelsGetattr do
      throw (.gap "stat filesystem is neither ext4, tmpfs nor devtmpfs")
  match found.metadata.kind with
  | .device .unknown => throw (.gap "stat of a device node whose device is unknown")
  | .device (.known _ number) => do
    if (found.metadata.fileSystemType.bind (·.properties.deviceNodeSize)).isNone then
      throw (.gap "stat of an ext4 device node, whose size is its on-disk inode's")
    unless number.valid do throw (.gap "stat of a device node whose number does not fit dev_t")
  | .regular | .directory | .symbolicLink _ => pure ()
  if found.metadata.kind matches .symbolicLink _ && found.metadata.encrypted != some false then
    throw (.gap "stat of a symbolic link that may be encrypted")
  checkUserAccess .write buffer (min structSize (Memory.Range.taskSize - buffer))
  let size ← match found.metadata.kind with
    | .directory => readWord
    | .symbolicLink _ | .regular | .device _ =>
      match size? kernel found with
      | some size => pure (BitVec.ofNat 64 size)
      | none => throw (.gap "stat regular-file size is unknown")
  let fields ← UntrackedFields.readWithSize size
  if allowed : SizeAllowed kernel found fields.size then
    let .value copied ← readAnswer | throw (.input .invalid)
    if bounded : copied ≤ min structSize (Memory.Range.taskSize - buffer) then
      return { fields with allowed, copied, copiedBounded := bounded }
    else throw (.input .invalid)
  else throw (.gap "stat modeled size does not fit the x86-64 field")

end Choice

structure TrackedFields where
  device : Nat
  inode : Nat
  linkCount : Nat
  mode : BitVec 32
  owner : UserId
  group : GroupId
  rdev : Nat

def TrackedFields.ofFile (found : FoundFile) : TrackedFields :=
  let metadata := found.metadata
  { device := metadata.device, inode := metadata.inode, linkCount := metadata.linkCount
    mode := metadata.mode ||| fileTypeBits metadata.kind, owner := metadata.owner
    group := metadata.group, rdev := encodedRdev metadata.kind }

def TrackedFields.ofTtyNode (node : Tty.Node) : TrackedFields :=
  { device := node.device, inode := node.inode, linkCount := node.linkCount
    mode := node.mode ||| FileMode.S_IFCHR, owner := node.owner, group := node.group
    rdev := node.deviceNumber.encode }

def TrackedFields.ofPipeNode (node : Pipe.Node) : TrackedFields :=
  { device := node.device, inode := node.inode, linkCount := node.linkCount
    mode := node.mode ||| FileMode.S_IFIFO, owner := node.owner, group := node.group, rdev := 0 }

def encode (tracked : TrackedFields) (fields : UntrackedFields) : List UInt8 :=
  word64 tracked.device ++
  word64 tracked.inode ++
  word64 tracked.linkCount ++
  word32 tracked.mode.toNat ++
  word32 tracked.owner.toNat ++
  word32 tracked.group.toNat ++
  word32 0 ++
  word64 tracked.rdev ++
  word64 fields.size.toNat ++
  word64 fields.blockSize.toNat ++
  word64 fields.blocks.toNat ++
  word64 fields.accessSeconds.toNat ++
  word64 fields.accessNanoseconds.toNat ++
  word64 fields.modificationSeconds.toNat ++
  word64 fields.modificationNanoseconds.toNat ++
  word64 fields.changeSeconds.toNat ++
  word64 fields.changeNanoseconds.toNat ++
  word64 0 ++ word64 0 ++ word64 0

def bytes {kernel : KernelData} {found : FoundFile} {buffer : Nat}
    (choice : Choice kernel found buffer) : List UInt8 :=
  encode (.ofFile found) choice.toUntrackedFields

private def copyOut (kernel : KernelData) (buffer : Nat) (struct : List UInt8) (copied : Nat) :
    SysM (BitVec 64) := do
  let some space := kernel.currentSpace? | throw .currentSpaceMissing
  checkShortCopyFault copied (space.accessiblePrefix kernel.backing .write buffer
    (min structSize (Memory.Range.taskSize - buffer)))
  let some kernel := kernel.copyToUser buffer (struct.take copied)
    | throw (.input .invalid)
  let result := if copied = structSize then 0 else Errno.EFAULT.result
  applyEffect (.returning result kernel)

def effect (kernel : KernelData) {found : FoundFile} {buffer : Nat}
    (choice : Choice kernel found buffer) : SysM (BitVec 64) :=
  copyOut kernel buffer (bytes choice) choice.copied

def reportTracked (kernel : KernelData) (tracked : TrackedFields) (buffer : Nat) :
    SysM (BitVec 64) := do
  let bound := min structSize (Memory.Range.taskSize - buffer)
  checkUserAccess .write buffer bound
  let fields ← UntrackedFields.readWithSize 0
  let .value copied ← readAnswer | throw (.input .invalid)
  if copied > bound then throw (.input .invalid)
  copyOut kernel buffer (encode tracked fields) copied

inductive LookupResult where
  | found (found : FoundFile)
  | failed (error : Errno)
  | gap (reason : String)

private def resolveGapReason : ResolveGap → String
  | .unknownDirectory => "stat path directory is unknown"
  | .unknownEntry => "stat path entry is outside the captured directory"
  | .unknownMetadata => "stat path metadata is unknown"
  | .unknownDirectoryFileSystem => "stat path directory filesystem type is unknown"
  | .unsupportedDirectoryFileSystem =>
    "stat path directory filesystem is neither ext4, tmpfs nor devtmpfs"
  | .unknownEncryption => "stat path encryption fact is unknown"
  | .mountCrossing => "stat path crosses a mount point"
  | .unmodeledAcl => "stat path search permission depends on an ACL"
  | .invalidSymlink => "stat path has an invalid symbolic-link target"
  | .protectedSymlink => "stat follows a protected symbolic link"
  | .protectedRegular => "stat path reaches a protected_regular check"
  | .encryptedDirectory => "stat path traverses an encrypted directory"

def lookupFrom (kernel : KernelData) (credentials : Credentials) (start : FileId)
    (path : List UInt8) (policy : FinalComponentPolicy) : LookupResult :=
  if let .error fact :=
      kernel.hostFacts.fileIdentitiesMapped.requireHoldsExcept (.fileIdentities "stat") then
    .gap fact.reason
  else
  match kernel.fileSystem.resolveFrom start credentials path policy with
  | .found file metadata => .found ⟨file, metadata⟩
  | .absent _ _ => .failed Errno.ENOENT
  | .error error => .failed error.toErrno
  | .gap reason => .gap (resolveGapReason reason)

def lookup (kernel : KernelData) (fsContext : FsContext) (credentials : Credentials)
    (path : List UInt8) (policy : FinalComponentPolicy) : LookupResult :=
  lookupFrom kernel credentials fsContext.currentDirectory path policy

def readLookupStorageError? : SysM (Option LookupStorageError) := do
  match ← peekError? with
  | some error =>
    match LookupStorageError.ofErrno? error with
    | some storage =>
      let _ ← readAnswer
      return some storage
    | none => return none
  | _ => return none

def LookupResult.reply : LookupResult → SysM (Except Errno FoundFile)
  | .gap reason => throw (.gap reason)
  | .failed error => do
    match ← readLookupStorageError? with
    | some storage => return .error storage.toErrno
    | none => return .error error
  | .found file => do
    match ← readLookupStorageError? with
    | some storage => return .error storage.toErrno
    | none => return .ok file

def reportPath (path buffer : Nat) (policy : FinalComponentPolicy) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let space ← getAddressSpace
  let fsContext ← getFsContext
  let credentials := (← getCurrentTask).credentials
  let allocation ← CopyPathAllocation.read
  if let .available := allocation then checkUserString path pathMax
  match copyPath space kernel.backing path allocation with
  | .error error => return error.toErrno.result
  | .copied path =>
    match ← (lookup kernel fsContext credentials path policy).reply with
    | .error error => return error.result
    | .ok found =>
      let choice ← Choice.read kernel found buffer
      effect kernel choice

end LinuxUser.Syscalls.Files.StatResult
