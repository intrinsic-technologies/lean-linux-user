import LinuxUser.Syscalls.Files
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.PathInit
import LinuxUser.FileSystem.Resolve
import LinuxUser.Driver.Open

namespace LinuxUser.Syscalls.Files.Open

open FileTable

def number : BitVec 64 := 2

structure Arguments where
  path : BitVec 64
  flags : BitVec 64
  mode : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1, raw.arg2, raw.arg3⟩

structure Request where
  dirfd : Int := At.AT_FDCWD
  pathAddress : Nat
  flags : BitVec 32
  mode : BitVec 32

def validFlags : BitVec 32 :=
  OpenFlags.O_ACCMODE ||| OpenFlags.O_CREAT ||| OpenFlags.O_EXCL ||| OpenFlags.O_NOCTTY |||
    OpenFlags.O_TRUNC ||| OpenFlags.O_APPEND ||| OpenFlags.O_NONBLOCK ||| OpenFlags.O_DSYNC |||
    OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_LARGEFILE |||
    OpenFlags.O_DIRECTORY ||| OpenFlags.O_NOFOLLOW ||| OpenFlags.O_NOATIME |||
    OpenFlags.O_CLOEXEC ||| OpenFlags.O_SYNC ||| OpenFlags.O_PATH ||| OpenFlags.__O_TMPFILE

def modeledFlags : BitVec 32 :=
  OpenFlags.O_ACCMODE ||| OpenFlags.O_CREAT ||| OpenFlags.O_EXCL ||| OpenFlags.O_NOCTTY ||| OpenFlags.O_TRUNC |||
    OpenFlags.O_APPEND ||| OpenFlags.O_NONBLOCK ||| OpenFlags.O_LARGEFILE |||
    OpenFlags.O_CLOEXEC ||| OpenFlags.O_DIRECTORY ||| OpenFlags.O_NOFOLLOW ||| OpenFlags.O_PATH

private def pathFlags : BitVec 32 :=
  OpenFlags.O_DIRECTORY ||| OpenFlags.O_NOFOLLOW ||| OpenFlags.O_PATH ||| OpenFlags.O_CLOEXEC

def Request.build (dirfd : Int) (path flags mode : BitVec 64) : Request :=
  let masked := BitVec.ofNat 32 flags.toNat &&& validFlags
  let pathNormalized := if masked &&& OpenFlags.O_PATH != 0 then masked &&& pathFlags else masked
  let flags := if pathNormalized &&& OpenFlags.O_PATH != 0 then pathNormalized
    else pathNormalized ||| OpenFlags.O_LARGEFILE
  { dirfd
    pathAddress := path.toNat
    flags
    mode := BitVec.ofNat 32 mode.toNat &&& FileMode.S_IALLUGO }

def Arguments.toRequest (arguments : Arguments) : Request :=
  Request.build At.AT_FDCWD arguments.path arguments.flags arguments.mode

def Request.creates (request : Request) : Bool := request.flags &&& OpenFlags.O_CREAT != 0
def Request.exclusive (request : Request) : Bool := request.flags &&& OpenFlags.O_EXCL != 0
def Request.nonblocking (request : Request) : Bool :=
  request.flags &&& OpenFlags.O_NONBLOCK != 0
def Request.directoryOnly (request : Request) : Bool :=
  request.flags &&& OpenFlags.O_DIRECTORY != 0
def Request.pathOnly (request : Request) : Bool :=
  request.flags &&& OpenFlags.O_PATH != 0

def Request.writes (request : Request) : Bool :=
  let access := request.flags &&& OpenFlags.O_ACCMODE
  access == 1 || access == 2 || access == 3

def Request.modifies (request : Request) : Bool :=
  request.writes || request.flags &&& OpenFlags.O_TRUNC != 0

def Request.truncates (request : Request) (deviceNode : Bool) : Bool :=
  request.flags &&& OpenFlags.O_TRUNC != 0 && !deviceNode

def Request.accessRequest (request : Request) : AccessRequest :=
  let access := request.flags &&& OpenFlags.O_ACCMODE
  { read := access == 0 || access == 2 || access == 3
    write := request.modifies }

def Request.flagsValid (request : Request) : Bool :=
  let access := request.flags &&& OpenFlags.O_ACCMODE
  !(request.creates && request.directoryOnly) &&
    !(request.flags &&& OpenFlags.__O_TMPFILE != 0 &&
      (request.flags &&& OpenFlags.O_DIRECTORY = 0 || access = 0))

def Request.hasUnmodeledFlags (request : Request) : Bool :=
  request.flags &&& (validFlags ^^^ modeledFlags) != 0

def Request.finalComponentPolicy (request : Request) : FinalComponentPolicy :=
  if request.creates then
    if request.exclusive then .createExclusive
    else if request.flags &&& OpenFlags.O_NOFOLLOW != 0 then
      .createWithoutFollowing
    else .createFollowing
  else if request.flags &&& OpenFlags.O_NOFOLLOW != 0 then
    if request.pathOnly then .withoutFollowing else .rejectSymlink
  else .follow

structure Resources where
  space : AddressSpace
  fileTable : FileTable
  fsContext : FsContext
  credentials : Credentials
  fileTableId : FileTableId
  descriptorLimit : Nat
  descriptorCeiling : Option Nat

def nofileLimit (process : Process) : Recorded Nat :=
  (process.limits.limit RLIMIT_NOFILE).map (·.soft.toNat)

def Resources.read : SysM Resources := do
  let task ← getCurrentTask
  let process ← getProcess
  let descriptorLimit ← (nofileLimit process).require .openNofile
  let space ← getAddressSpace
  let fileTable ← getFileTable
  let fsContext ← getFsContext
  return {
    space, fileTable, fsContext, descriptorLimit
    descriptorCeiling := (← get).kernel.descriptorCeilingNat
    credentials := task.credentials
    fileTableId := task.fileTable }

private def isSymbolicLink : FileKind → Bool
  | .symbolicLink _ => true
  | .regular | .directory | .device _ => false

inductive PreparationResult where
  | ready (path : List UInt8)
  | fixedFailure (error : Errno)
  | pathFailure (error : Errno)
  | gap (reason : String)

def prepare (kernel : KernelData) (resources : Resources) (request : Request) : PreparationResult :=
  if !request.flagsValid then .fixedFailure Errno.EINVAL
  else if request.hasUnmodeledFlags then .gap "open flag behavior is outside the model"
  else
    match copyPath resources.space kernel.backing request.pathAddress with
    | .copied path => .ready path
    | .error error => .pathFailure error.toErrno

inductive LookupResult where
  | existing (file : FileId) (metadata : FileMetadata)
  | creatable (parent : FileId) (name : List UInt8) (parentMetadata : FileMetadata)
  | failed (error : Errno)
  | gap (reason : String)

private def resolveGapReason : ResolveGap → String
  | .unknownDirectory => "open path directory is unknown"
  | .unknownEntry => "open path entry is outside the captured directory"
  | .unknownMetadata => "open path metadata is unknown"
  | .unknownDirectoryFileSystem => "open path directory filesystem type is unknown"
  | .unsupportedDirectoryFileSystem =>
    "open path directory filesystem is neither ext4 nor tmpfs"
  | .unknownEncryption => "open path encryption fact is unknown"
  | .mountCrossing => "open path crosses a mount point"
  | .unmodeledAcl => "open path search permission depends on an ACL"
  | .invalidSymlink => "open path has an invalid symbolic-link target"
  | .protectedSymlink => "open follows a protected symbolic link"
  | .protectedRegular =>
    "open O_CREAT target is another user's protected_regular file in a sticky directory"
  | .encryptedDirectory => "open path traverses an encrypted directory"

private def creationGapReason (type : FileSystemType) : String :=
  if type.properties.implementation.isNone then "open filesystem is neither ext4 nor tmpfs"
  else s!"open creation on {type.name} is outside the model"

def startsWalk (kernel : KernelData) (resources : Resources) (request : Request)
    (path : List UInt8) : Bool :=
  PathInit.lookupStart kernel resources.fileTable resources.fsContext request.dirfd path
    matches .directory _

def lookup (kernel : KernelData) (resources : Resources) (request : Request)
    (path : List UInt8) : LookupResult :=
  match PathInit.lookupStart kernel resources.fileTable resources.fsContext request.dirfd path with
  | .failed error => .failed error
  | .gap reason => .gap reason
  | .directory start =>
  if let .error fact :=
      kernel.hostFacts.fileIdentitiesMapped.requireHoldsExcept (.fileIdentities "open") then
    .gap fact.reason
  else
  match kernel.fileSystem.resolveFrom start resources.credentials path
      request.finalComponentPolicy with
  | .error .notFound => .failed Errno.ENOENT
  | .error .notDirectory => .failed Errno.ENOTDIR
  | .error .isDirectory => .failed Errno.EISDIR
  | .error .symlinkLoop => .failed Errno.ELOOP
  | .error .nameTooLong => .failed Errno.ENAMETOOLONG
  | .error .accessDenied => .failed Errno.EACCES
  | .gap reason => .gap (resolveGapReason reason)
  | .found file metadata =>
    if request.pathOnly then
      if request.directoryOnly && metadata.kind != .directory then .failed Errno.ENOTDIR
      else .existing file metadata
    else if request.creates && request.exclusive then .failed Errno.EEXIST
    else if request.directoryOnly && metadata.kind != .directory then .failed Errno.ENOTDIR
    else if metadata.kind == .directory && (request.creates || request.modifies) then
      .failed Errno.EISDIR
    else if request.creates && request.flags &&& OpenFlags.O_NOFOLLOW != 0 &&
        isSymbolicLink metadata.kind then .failed Errno.ELOOP
    else if kernel.fileSystem.isDeviceNode file && metadata.noDeviceMount then .failed Errno.EACCES
    else if metadata.readOnlyMount && request.modifies &&
        !kernel.fileSystem.isDeviceNode file then .failed Errno.EROFS
    else if metadata.immutable && request.modifies then .failed Errno.EPERM
    else
      match checkPermission metadata resources.credentials request.accessRequest with
      | .denied => .failed Errno.EACCES
      | .unmodeledAcl => .gap "open permission depends on an ACL"
      | .permitted =>
        match checkedOpenImplementation metadata with
        | .error reason => .gap reason
        | .ok _ => .existing file metadata
  | .absent parent name =>
    if !request.creates then .failed Errno.ENOENT
    else
      match kernel.fileSystem.metadata.get? parent with
      | none => .gap "open creation parent metadata is unknown"
      | some metadata =>
        if metadata.linkCount = 0 then .failed Errno.ENOENT
        else if metadata.encrypted.isNone || metadata.verity.isNone || metadata.dax.isNone then
          .gap "open creation parent feature facts are unknown"
        else if metadata.encrypted == some true || metadata.verity == some true ||
            metadata.dax == some true then
          .gap "open creation parent uses encryption, verity or DAX"
        else if metadata.readOnlyMount then .failed Errno.EROFS
        else if metadata.immutable then .failed Errno.EPERM
        else
          match checkPermission metadata resources.credentials
              { write := true, execute := true } with
          | .denied => .failed Errno.EACCES
          | .unmodeledAcl => .gap "open creation permission depends on an ACL"
          | .permitted =>
            if metadata.hasAcl then .gap "open creation parent may have a default ACL" else
            match metadata.fileSystemType with
            | none => .gap "open filesystem type is unknown"
            | some type =>
              if type.properties.createsFiles then .creatable parent name metadata
              else .gap (creationGapReason type)

def afterLookupDeterministicError (request : Request) (metadata : FileMetadata)
    (deviceNode inUseForExec : Bool) : Option Errno :=
  let access := request.flags &&& OpenFlags.O_ACCMODE
  if metadata.appendOnly &&
      ((request.writes && request.flags &&& OpenFlags.O_APPEND = 0) ||
        request.truncates deviceNode) then
    some Errno.EPERM
  else if inUseForExec && (access == OpenFlags.O_WRONLY || access == OpenFlags.O_RDWR ||
      request.truncates deviceNode) then some Errno.ETXTBSY
  else none

def ext4FileOpenErrorAllowed (metadata : FileMetadata) (error : Errno) : Bool :=
  metadata.kind == .regular &&
    (implementationOf metadata).any (·.openCallbackErrors.contains error)

def leaseBreakErrorAllowed (request : Request) (metadata : FileMetadata) (error : Errno) : Bool :=
  metadata.kind == .regular &&
    (error == Errno.ENOMEM || (request.nonblocking && error == Errno.EAGAIN))

def createdAfterLookupErrorAllowed (request : Request) (metadata : FileMetadata)
    (error : Errno) : Bool :=
  ext4FileOpenErrorAllowed metadata error || leaseBreakErrorAllowed request metadata error

def writersExcludeLeases (kernel : KernelData) (file : FileId) : Bool :=
  (kernel.openFiles.openFiles.toList.filter fun (_, openFile) => match openFile.target.testFile with
    | .is id => id == file && openFile.writable?.isSome
    | .isNot => false
    | .unknown => false).length ≥ 2

def existingAfterLookupErrorAllowed (request : Request) (metadata : FileMetadata)
    (deviceNode inUseForExec leaseExcluded : Bool) (error : Errno) (nsmMinor : Option Nat := none) : Bool :=
  !request.pathOnly &&
  match afterLookupDeterministicError request metadata deviceNode inUseForExec with
  | some expected => error == expected
  | none =>
    (metadata.kind.specialDevice?.bind (Driver.registered? nsmMinor)).any (·.openErrorAllowed error) ||
    !deviceNode &&
      ((metadata.kind == .regular && request.modifies && error == Errno.ETXTBSY) ||
        (!leaseExcluded && leaseBreakErrorAllowed request metadata error) ||
        ext4FileOpenErrorAllowed metadata error ||
        (request.writes && error == Errno.EBADMSG && metadata.kind == .regular &&
          (implementationOf metadata).any (·.quotaChecksumErrors)))

inductive OpenFileAllocationError where
  | systemWideLimit
  | outOfMemory

def OpenFileAllocationError.toErrno : OpenFileAllocationError → Errno
  | .systemWideLimit => .ENFILE
  | .outOfMemory => .ENOMEM

inductive CreationError where
  | noSpace
  | quotaExceeded
  | outOfMemory
  | io
  | corruption
  | badChecksum
  | emergencyReadOnly
  deriving BEq

namespace CreationError

def toErrno : CreationError → Errno
  | .noSpace => .ENOSPC
  | .quotaExceeded => .EDQUOT
  | .outOfMemory => .ENOMEM
  | .io => .EIO
  | .corruption => .EUCLEAN
  | .badChecksum => .EBADMSG
  | .emergencyReadOnly => .EROFS

def ofErrno? (error : Errno) : Option CreationError :=
  if error == Errno.ENOSPC then some .noSpace
  else if error == Errno.EDQUOT then some .quotaExceeded
  else if error == Errno.ENOMEM then some .outOfMemory
  else if error == Errno.EIO then some .io
  else if error == Errno.EUCLEAN then some .corruption
  else if error == Errno.EBADMSG then some .badChecksum
  else if error == Errno.EROFS then some .emergencyReadOnly
  else none

def allowedFor (error : CreationError) (metadata : FileMetadata) : Bool :=
  (error != .emergencyReadOnly && error != .badChecksum) ||
    (implementationOf metadata).any (·.journalErrors)

end CreationError

inductive TruncationError where
  | outOfMemory
  | io
  | corruption
  | badChecksum

namespace TruncationError

def toErrno : TruncationError → Errno
  | .outOfMemory => .ENOMEM
  | .io => .EIO
  | .corruption => .EUCLEAN
  | .badChecksum => .EBADMSG

def ofErrno? (error : Errno) : Option TruncationError :=
  if error == Errno.ENOMEM then some .outOfMemory
  else if error == Errno.EIO then some .io
  else if error == Errno.EUCLEAN then some .corruption
  else if error == Errno.EBADMSG then some .badChecksum
  else none

end TruncationError

private def createdMetadata (resources : Resources) (request : Request)
    (parent : FileMetadata) (inode : Nat) : FileMetadata where
  kind := .regular
  fileSystemType := parent.fileSystemType
  fileCapabilities := .known false
  mode := creationMode parent resources.credentials request.mode resources.fsContext.umask
  owner := resources.credentials.fsuid
  group := creationGroup parent resources.credentials
  device := parent.device
  inode := inode
  linkCount := 1
  maxBytes := parent.maxBytes

private def create (kernel : KernelData) (resources : Resources) (parent : FileId)
    (name : List UInt8) (parentMetadata : FileMetadata) (request : Request) (inode : Nat) :
    FileId × KernelData :=
  let file := kernel.freshFile
  let metadata := createdMetadata resources request parentMetadata inode
  (file, { kernel with fileSystem := kernel.fileSystem.createRegular parent name metadata file })

inductive TruncationFailureState where
  | unchanged
  | sizeChanged

inductive Failure (kernel : KernelData) (resources : Resources)
    (request : Request) : Errno → Type where
  | preparation (error : Errno)
      (allowed : match prepare kernel resources request with
        | .fixedFailure expected => error = expected
        | .pathFailure expected => error = expected ∨ error = Errno.ENOMEM
        | .ready _ => error = Errno.ENOMEM
        | .gap _ => False) : Failure kernel resources request error
  | descriptor (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (failure : DescriptorReservationFailure resources.fileTable resources.descriptorLimit
        resources.descriptorCeiling 0) :
      Failure kernel resources request failure.error.toErrno
  | openFile (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (failure : OpenFileAllocationError) : Failure kernel resources request failure.toErrno
  | lookupDeterministic
      (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (error : Errno) (occurs : lookup kernel resources request path = .failed error) :
      Failure kernel resources request error
  | lookupAllocation
      (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (started : startsWalk kernel resources request path = true) :
      Failure kernel resources request Errno.ENOMEM
  | lookupStorage
      (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (error : LookupStorageError) (started : startsWalk kernel resources request path = true)
      (reached : match lookup kernel resources request path with
        | .gap _ => False
        | _ => True) : Failure kernel resources request error.toErrno
  | existingAfterLookup
      (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (file : FileId) (metadata : FileMetadata)
      (target : lookup kernel resources request path = .existing file metadata)
      (error : Errno)
      (allowed : existingAfterLookupErrorAllowed request metadata
        (kernel.fileSystem.isDeviceNode file) (kernel.fileInUseForExec file) (writersExcludeLeases kernel file) error kernel.hostFacts.nsmMinor = true) :
      Failure kernel resources request error
  | creation (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (parent : FileId) (name : List UInt8) (parentMetadata : FileMetadata)
      (target : lookup kernel resources request path = .creatable parent name parentMetadata)
      (error : CreationError) (allowed : error.allowedFor parentMetadata = true) :
      Failure kernel resources request error.toErrno
  | createdAfterLookup
      (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (parent : FileId) (name : List UInt8) (parentMetadata : FileMetadata)
      (target : lookup kernel resources request path = .creatable parent name parentMetadata)
      (inode : Nat) (fresh : kernel.FreshInode parentMetadata.device inode)
      (error : Errno)
      (allowed : createdAfterLookupErrorAllowed request
        (createdMetadata resources request parentMetadata inode) error = true) :
      Failure kernel resources request error
  | truncation
      (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (file : FileId) (metadata : FileMetadata)
      (target : lookup kernel resources request path = .existing file metadata)
      (requested : request.truncates (kernel.fileSystem.isDeviceNode file) = true)
      (regular : metadata.kind = .regular) (error : TruncationError)
      (state : TruncationFailureState) : Failure kernel resources request error.toErrno

def openTarget (kernel : KernelData) (request : Request) (file : FileId)
    (metadata : FileMetadata) : Except String (OpenTarget × KernelData) :=
  if request.pathOnly then .ok (.file file, kernel) else
  match metadata.kind with
  | .device device =>
    (kernel.openDevice file device).map fun (driverFile, kernel) => (.driver driverFile, kernel)
  | .regular | .directory | .symbolicLink _ => .ok (.file file, kernel)

inductive Choice (kernel : KernelData) (resources : Resources) (request : Request) where
  | openedExisting
      (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (file : FileId) (metadata : FileMetadata)
      (target : lookup kernel resources request path = .existing file metadata)
      (afterLookup : afterLookupDeterministicError request metadata
        (kernel.fileSystem.isDeviceNode file) (kernel.fileInUseForExec file) = none)
      (opened : OpenTarget) (openedKernel : KernelData)
      (opening : openTarget kernel request file metadata = .ok (opened, openedKernel))
  | created (reservation : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
      (path : List UInt8) (copied : prepare kernel resources request = .ready path)
      (parent : FileId) (name : List UInt8) (parentMetadata : FileMetadata)
      (target : lookup kernel resources request path = .creatable parent name parentMetadata)
      (inode : Nat) (fresh : kernel.FreshInode parentMetadata.device inode)
  | failed (error : Errno) (failure : Failure kernel resources request error)

inductive FailurePacketTag where
  | preparation
  | descriptor
  | openFile
  | lookup
  | afterLookup
  | creation
  | truncationUnchanged
  | truncationSizeChanged

namespace FailurePacketTag

def toAnswers : FailurePacketTag → List Answer
  | .preparation => [.flag false, .flag false, .flag false]
  | .descriptor => [.flag false, .flag false, .flag true]
  | .openFile => [.flag false, .flag true, .flag false]
  | .lookup => [.flag false, .flag true, .flag true]
  | .afterLookup => [.flag true, .flag false, .flag false]
  | .creation => [.flag true, .flag false, .flag true]
  | .truncationUnchanged => [.flag true, .flag true, .flag false]
  | .truncationSizeChanged => [.flag true, .flag true, .flag true]

def appendTo (tag : FailurePacketTag) (payload : List Answer) : List Answer :=
  payload ++ tag.toAnswers

def read : SysM FailurePacketTag := do
  let first ← readAnswer
  let second ← readAnswer
  let third ← readAnswer
  match first, second, third with
  | .flag false, .flag false, .flag false => return .preparation
  | .flag false, .flag false, .flag true => return .descriptor
  | .flag false, .flag true, .flag false => return .openFile
  | .flag false, .flag true, .flag true => return .lookup
  | .flag true, .flag false, .flag false => return .afterLookup
  | .flag true, .flag false, .flag true => return .creation
  | .flag true, .flag true, .flag false => return .truncationUnchanged
  | .flag true, .flag true, .flag true => return .truncationSizeChanged
  | _, _, _ => throw (.input .invalid)

end FailurePacketTag

namespace Failure

def packetTag {kernel : KernelData} {resources : Resources} {request : Request} {error : Errno} :
    Failure kernel resources request error → FailurePacketTag
  | .preparation .. => .preparation
  | .descriptor .. => .descriptor
  | .openFile .. => .openFile
  | .lookupDeterministic .. | .lookupAllocation .. | .lookupStorage .. => .lookup
  | .existingAfterLookup .. | .createdAfterLookup .. => .afterLookup
  | .creation .. => .creation
  | .truncation _ _ _ _ _ _ _ _ _ .unchanged => .truncationUnchanged
  | .truncation _ _ _ _ _ _ _ _ _ .sizeChanged => .truncationSizeChanged

end Failure

namespace Choice

def toAnswers {kernel : KernelData} {resources : Resources} {request : Request}
    (choice : Choice kernel resources request) : List Answer :=
  match choice with
  | .openedExisting reservation .. => [.value reservation.descriptor]
  | .created reservation _ _ _ _ _ _ inode _ => [.value reservation.descriptor, .value inode]
  | .failed error failure =>
    let payload := match failure with
      | .preparation .. | .descriptor .. => [.error error]
      | .openFile reservation .. | .lookupDeterministic reservation .. |
          .lookupAllocation reservation .. | .lookupStorage reservation .. |
          .existingAfterLookup reservation .. | .creation reservation .. |
          .createdAfterLookup reservation .. |
          .truncation reservation .. =>
        [.value reservation.descriptor, .error error]
    let createdInode := match failure with
      | .createdAfterLookup _ _ _ _ _ _ _ inode .. => [.value inode]
      | _ => []
    FailurePacketTag.appendTo failure.packetTag payload ++ createdInode

private def reservation (resources : Resources) (descriptor : Nat) :
    Option (DescriptorReservation resources.fileTable resources.descriptorLimit 0) :=
  if lowest : LowestFree resources.fileTable resources.descriptorLimit 0 descriptor then
    some ⟨descriptor, lowest⟩
  else none

private def decodeTruncationFailure (kernel : KernelData) (resources : Resources)
    (request : Request)
    (reserved : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
    (path : List UInt8) (copied : prepare kernel resources request = .ready path)
    (file : FileId) (metadata : FileMetadata)
    (target : lookup kernel resources request path = .existing file metadata) (error : Errno)
    (state : TruncationFailureState) : SysM (Choice kernel resources request) := do
  if requested : request.truncates (kernel.fileSystem.isDeviceNode file) = true then
    if regular : metadata.kind = .regular then
      if kernel.fileInUseForExec file then throw (.input .invalid)
      if (metadata.removePrivileges resources.credentials).mode != metadata.mode then
        throw (.gap "open truncation failure may follow the removal of set-ID privileges")
      match TruncationError.ofErrno? error with
      | some truncationError =>
        return .failed truncationError.toErrno
          (.truncation reserved path copied file metadata target requested regular
            truncationError state)
      | none => throw (.input .invalid)
    else throw (.input .invalid)
  else throw (.input .invalid)

private def decodeAfterLookup (kernel : KernelData) (resources : Resources) (request : Request)
    (reserved : DescriptorReservation resources.fileTable resources.descriptorLimit 0)
    (path : List UInt8) (copied : prepare kernel resources request = .ready path)
    (failure : Option (Errno × FailurePacketTag)) :
    SysM (Choice kernel resources request) := do
  if let some (error, .lookup) := failure then
    if started : startsWalk kernel resources request path = true then
      if error = Errno.ENOMEM then
        return .failed Errno.ENOMEM (.lookupAllocation reserved path copied started)
      if let some storage := LookupStorageError.ofErrno? error then
        match reached : lookup kernel resources request path with
        | .gap reason => throw (.gap reason)
        | .failed _ | .existing _ _ | .creatable _ _ _ =>
          return .failed storage.toErrno
            (.lookupStorage reserved path copied storage started (by simp [reached]))
  match target : lookup kernel resources request path with
  | .failed expected =>
    match failure with
    | some (error, .lookup) =>
      if _same : error = expected then
        return .failed expected (.lookupDeterministic reserved path copied expected target)
      else throw (.input .invalid)
    | _ => throw (.input .invalid)
  | .gap reason => throw (.gap reason)
  | .existing file metadata =>
    if request.modifies && kernel.interpreterMapped file then
      throw (.gap "open for writing of a file an address space maps as its ELF interpreter")
    if let .error reason := openTarget kernel request file metadata then
      if (afterLookupDeterministicError request metadata
          (kernel.fileSystem.isDeviceNode file) (kernel.fileInUseForExec file)).isNone then
        match failure with
        | none | some (_, .afterLookup) | some (_, .truncationUnchanged) |
            some (_, .truncationSizeChanged) => throw (.gap reason)
        | some (_, _) => pure ()
    match failure with
    | none =>
      match afterLookup : afterLookupDeterministicError request metadata
          (kernel.fileSystem.isDeviceNode file) (kernel.fileInUseForExec file) with
      | none =>
        match opening : openTarget kernel request file metadata with
        | .ok (opened, openedKernel) =>
          return .openedExisting reserved path copied file metadata target afterLookup opened
            openedKernel opening
        | .error reason => throw (.gap reason)
      | some _ => throw (.input .missing)
    | some (error, .afterLookup) =>
      if allowed : existingAfterLookupErrorAllowed request metadata
          (kernel.fileSystem.isDeviceNode file) (kernel.fileInUseForExec file) (writersExcludeLeases kernel file) error kernel.hostFacts.nsmMinor = true then
        return .failed error
          (.existingAfterLookup reserved path copied file metadata target error allowed)
      else throw (.input .invalid)
    | some (error, .truncationUnchanged) =>
      decodeTruncationFailure kernel resources request reserved path copied file metadata target
        error .unchanged
    | some (error, .truncationSizeChanged) =>
      decodeTruncationFailure kernel resources request reserved path copied file metadata target
        error .sizeChanged
    | some (_, _) => throw (.input .invalid)
  | .creatable parent name parentMetadata =>
    match failure with
    | none =>
      match ← readAnswer with
      | .value inode =>
        if fresh : kernel.FreshInode parentMetadata.device inode then
          return .created reserved path copied parent name parentMetadata target inode fresh
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    | some (error, .creation) =>
      let some creation := CreationError.ofErrno? error | throw (.input .invalid)
      if allowed : creation.allowedFor parentMetadata = true then
        return .failed creation.toErrno
          (.creation reserved path copied parent name parentMetadata target creation allowed)
      else throw (.input .invalid)
    | some (error, .afterLookup) =>
      match ← readAnswer with
      | .value inode =>
        if fresh : kernel.FreshInode parentMetadata.device inode then
          let metadata := createdMetadata resources request parentMetadata inode
          if allowed : createdAfterLookupErrorAllowed request metadata error = true then
            return .failed error
              (.createdAfterLookup reserved path copied parent name parentMetadata target inode
                fresh error allowed)
          else throw (.input .invalid)
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    | some (_, _) => throw (.input .invalid)

def read (kernel : KernelData) (resources : Resources)
    (request : Request) : SysM (Choice kernel resources request) := do
  match copied : prepare kernel resources request with
  | .gap reason => throw (.gap reason)
  | .fixedFailure expected =>
    match ← readAnswer with
    | .error error =>
      match ← FailurePacketTag.read with
      | .preparation =>
        if same : error = expected then
          return .failed expected (.preparation expected (by simp [copied]))
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    | _ => throw (.input .invalid)
  | .pathFailure expected =>
    match ← readAnswer with
    | .error error =>
      match ← FailurePacketTag.read with
      | .preparation =>
        if same : error = expected then
          return .failed expected (.preparation expected (by simp [copied]))
        else if allocation : error = Errno.ENOMEM then
          return .failed error (.preparation error (by simp [copied, allocation]))
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    | _ => throw (.input .invalid)
  | .ready path =>
    match ← readAnswer with
    | .error error =>
      match ← FailurePacketTag.read with
      | .preparation =>
        if same : error = Errno.ENOMEM then
          return .failed error (.preparation error (by simp [copied, same]))
        else throw (.input .invalid)
      | .descriptor =>
        if error = Errno.EMFILE then
          if full : DescriptorReservationFailureAllowed resources.fileTable
              resources.descriptorLimit resources.descriptorCeiling 0 .descriptorTableFull then
            return .failed Errno.EMFILE
              (.descriptor path copied ⟨.descriptorTableFull, full⟩)
          else if refused : DescriptorReservationFailureAllowed resources.fileTable
              resources.descriptorLimit resources.descriptorCeiling 0 (.growthFailed .refused) then
            return .failed Errno.EMFILE
              (.descriptor path copied ⟨.growthFailed .refused, refused⟩)
          else throw (.input .invalid)
        else if same : error = Errno.ENOMEM then
          if allowed : DescriptorReservationFailureAllowed resources.fileTable
              resources.descriptorLimit resources.descriptorCeiling 0
              (.growthFailed .outOfMemory) then
            return .failed Errno.ENOMEM
              (.descriptor path copied ⟨.growthFailed .outOfMemory, allowed⟩)
          else throw (.input .invalid)
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    | .value descriptor =>
      let some reserved := reservation resources descriptor | throw (.input .invalid)
      match ← peekAnswer? with
      | none | some (.value _) => decodeAfterLookup kernel resources request reserved path copied none
      | some (.error error) =>
        let _ ← readAnswer
        let tag ← FailurePacketTag.read
        match tag with
        | .openFile =>
          if same : error = Errno.ENFILE then
            return .failed Errno.ENFILE (.openFile reserved path copied .systemWideLimit)
          else if same : error = Errno.ENOMEM then
            return .failed Errno.ENOMEM (.openFile reserved path copied .outOfMemory)
          else throw (.input .invalid)
        | .lookup | .afterLookup | .creation | .truncationUnchanged |
            .truncationSizeChanged =>
          decodeAfterLookup kernel resources request reserved path copied (some (error, tag))
        | .preparation | .descriptor => throw (.input .invalid)
      | _ => throw (.input .invalid)
    | _ => throw (.input .invalid)

end Choice

def openStatus (flags : BitVec 32) : BitVec 32 :=
  flags &&& ~~~(OpenFlags.O_CREAT ||| OpenFlags.O_EXCL ||| OpenFlags.O_NOCTTY ||| OpenFlags.O_TRUNC |||
    OpenFlags.O_CLOEXEC)

private def installOpen (kernel : KernelData) (resources : Resources)
    (descriptor : DescriptorNumber) (target : OpenTarget) (flags : BitVec 32) : KernelData :=
  kernel.installOpenFile resources.fileTableId descriptor
    { target, offset := 0, status := openStatus flags }
    (flags &&& OpenFlags.O_CLOEXEC != 0)

private def truncateOnOpen (kernel : KernelData) (resources : Resources) (file : FileId)
    (metadata : FileMetadata)
    (request : Request) : KernelData :=
  if request.truncates (kernel.fileSystem.isDeviceNode file) && metadata.kind == .regular then
    kernel.truncateFile file 0 resources.credentials
  else kernel

private def kernelAfterFailure (kernel : KernelData) {resources : Resources} {request : Request}
    {error : Errno} : Failure kernel resources request error → KernelData
  | .createdAfterLookup _ _ _ parent name parentMetadata _ inode _ _ _ =>
    (create kernel resources parent name parentMetadata request inode).2
  | .truncation _ _ _ file _ _ _ _ _ .sizeChanged => kernel.truncateFileContents file 0
  | _ => kernel

def effect (kernel : KernelData) (resources : Resources) (request : Request)
    (choice : Choice kernel resources request) : Effect :=
  match choice with
  | .failed error failure => .returning error.result (kernelAfterFailure kernel failure)
  | .openedExisting reservation _ _ file metadata _ _ target openedKernel _ =>
    let kernel := truncateOnOpen openedKernel resources file metadata request
    .returning (BitVec.ofNat 64 reservation.descriptor)
      (installOpen kernel resources reservation.descriptor target request.flags)
  | .created reservation _ _ parent name parentMetadata _ inode _ =>
    let (file, kernel) := create kernel resources parent name parentMetadata request inode
    .returning (BitVec.ofNat 64 reservation.descriptor)
      (installOpen kernel resources reservation.descriptor (.file file) request.flags)

def Request.execute (request : Request) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let resources ← Resources.read
  if request.flagsValid && !request.hasUnmodeledFlags then
    checkUserString request.pathAddress pathMax
  let choice ← Choice.read kernel resources request
  applyEffect (effect kernel resources request choice)

def execute (arguments : Arguments) : SysM (BitVec 64) :=
  arguments.toRequest.execute

end LinuxUser.Syscalls.Files.Open
