import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Iovec
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.FileOperations.Types

namespace LinuxUser.Syscalls.Files.Writev

variable {table : FileTable}

namespace FileTarget

structure Context (kernel : KernelData) (table : FileTable)
    extends FileContext kernel table where
  space : AddressSpace
  limit : ResourceLimit
  credentials : Credentials
  iovecs : ImportedIovecs
  writable : OpenFile.Writable toFileContext.toDescriptorContext.openFile
  rangeValid : TransferRangeValid toFileContext.toDescriptorContext.openFile.offset iovecs.request

def Context.toTransfer {kernel : KernelData}
    (context : Context kernel table) : WriteIovecTransferContext := {
  space := context.space
  limit := context.limit
  file := context.toFileContext.file
  kind := context.toFileContext.metadata.kind
  openFile := context.toFileContext.toDescriptorContext.openFile
  iovecs := context.iovecs
  position := context.openFile.offset
  seals := context.toFileContext.metadata.seals
  maxBytes := context.toFileContext.metadata.maxBytes.toOption }

abbrev Choice (kernel : KernelData) (context : Context kernel table) :=
  TransferChoice .write .current WriteError
    (WriteIovecTransferSuccess kernel context.toTransfer)
    (WriteIovecTransferStopped kernel context.toTransfer)

end FileTarget

namespace TtyTarget

structure Context (kernel : KernelData) (table : FileTable)
    extends DescriptorContext kernel table where
  space : AddressSpace
  ttyId : TtyId
  tty : Tty
  targetIsTty : toDescriptorContext.openFile.target = .tty ttyId
  writable : OpenFile.Writable toDescriptorContext.openFile
  iovecs : ImportedIovecs
  readablePrefix : Nat
  readablePrefix_eq : readablePrefix = iovecsAccessible space kernel .read iovecs.buffers
  bound : Nat
  bound_eq : bound = ttyWriteBound (toDescriptorContext.openFile.hasFlag OpenFlags.O_NONBLOCK)
    iovecs.request readablePrefix

abbrev Choice (kernel : KernelData) (context : Context kernel table) :=
  TtyWriteChoice (context.openFile.hasFlag OpenFlags.O_NONBLOCK) context.iovecs.request context.bound

end TtyTarget

inductive Context (kernel : KernelData) (table : FileTable) where
  | file (context : FileTarget.Context kernel table)
  | tty (context : TtyTarget.Context kernel table)

def Choice (kernel : KernelData) : Context kernel table → Type
  | .file context => FileTarget.Choice kernel context
  | .tty context => TtyTarget.Choice kernel context

namespace FileTarget.Choice

def toAnswers {kernel : KernelData} {context : FileTarget.Context kernel table}
    (choice : FileTarget.Choice kernel context) : List Answer :=
  match choice with
  | .failedBeforeTransfer failure => failure.toAnswers
  | .transferred success => [.value success.count.val, .ok]
  | .stoppedDuringTransfer stopped =>
    [.value stopped.written.val] ++ stopped.error.toAnswers

def read (kernel : KernelData) (context : FileTarget.Context kernel table)
    (regular : Option (WriteIovecRegularContext kernel context.toTransfer)) :
    SysM (FileTarget.Choice kernel context) := do
  if context.toFileContext.metadata.kind == .regular then
    kernel.hostFacts.fileIdentitiesMapped.requireHolds (.fileIdentities "writev")
  match ← readAnswer with
  | .error error =>
    let failure ← WriteError.read error
    unless failure.allowedAfterIovecs context.toFileContext.metadata
        (regular.map (·.toWriteIovecKnownContext)) 0 do throw (.input .invalid)
    return .failedBeforeTransfer failure
  | .value count =>
    let some regular := regular | throw (.gap "regular-file writev contents are unknown")
    if bounded : count ≤ regular.bound then
      match ← readAnswer with
      | .ok =>
        let zeroAllowed := context.iovecs.request = 0 ∨ regular.readablePrefix = 0
        let some count := transferCount? count regular.bound zeroAllowed
          | throw (.input .invalid)
        return .transferred ⟨regular, count⟩
      | .error error =>
        let failure ← WriteError.read error
        unless failure.allowedAfterIovecs context.toFileContext.metadata
            (some regular.toWriteIovecKnownContext) count do throw (.input .invalid)
        if allowed : failure.mayFollowProgress = true then
          return .stoppedDuringTransfer ⟨regular, failure, allowed, ⟨count, bounded⟩⟩
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

end FileTarget.Choice

namespace Choice

def toAnswers {kernel : KernelData} {context : Context kernel table}
    (choice : Choice kernel context) : List Answer :=
  match context, choice with
  | .file _, choice => FileTarget.Choice.toAnswers choice
  | .tty _, choice => TtyWriteChoice.toAnswers choice

def read (kernel : KernelData) : (context : Context kernel table) → SysM (Choice kernel context)
  | .file context =>
    let known := writeIovecKnownContext? kernel context.toTransfer
    FileTarget.Choice.read kernel context
      (known.bind (writeIovecRegularContext? kernel context.toTransfer))
  | .tty context =>
    TtyWriteChoice.read (context.openFile.hasFlag OpenFlags.O_NONBLOCK)
      context.iovecs.request context.bound

end Choice

private def FileTarget.effect (kernel : KernelData) (context : FileTarget.Context kernel table)
    (choice : FileTarget.Choice kernel context) : Effect :=
  match choice with
  | .failedBeforeTransfer failure =>
    let kernel := if failure.removesFilePrivileges then
      kernel.removeFilePrivileges context.toFileContext.file context.credentials
    else kernel
    .returning failure.toErrno.result kernel
  | .transferred success =>
    let count := success.count.val
    if count = 0 then .returning 0 kernel else
    let bytes := writeIovecTransferBytes kernel context.toTransfer count
    let kernel := kernel.writeFile context.toFileContext.file
      success.regular.effectivePosition bytes
    let kernel := kernel.removeFilePrivileges context.toFileContext.file context.credentials
    .returning (BitVec.ofNat 64 count) (kernel.setOpenFileOffset context.entry.openFileId
      context.openFile (success.regular.effectivePosition + count))
  | .stoppedDuringTransfer stopped =>
    let count := stopped.written.val
    let bytes := writeIovecTransferBytes kernel context.toTransfer count
    let kernel := kernel.writeFile context.toFileContext.file
      stopped.regular.effectivePosition bytes
    let kernel := kernel.removeFilePrivileges context.toFileContext.file context.credentials
    if count = 0 then .returning stopped.error.toErrno.result kernel
    else .returning (BitVec.ofNat 64 count) (kernel.setOpenFileOffset context.entry.openFileId
      context.openFile (stopped.regular.effectivePosition + count))

private def TtyTarget.effect (kernel : KernelData) (context : TtyTarget.Context kernel table) :
    TtyTarget.Choice kernel context → Effect
  | .wouldBlock _ | .nonblockingFull _ _ => .returning Errno.EAGAIN.result kernel
  | .outOfMemory _ => .returning Errno.ENOMEM.result kernel
  | .blocking _ | .nonblockingEmpty _ _ =>
    if context.iovecs.request ≠ 0 ∧ context.bound = 0 then
      .returning Errno.EFAULT.result kernel
    else
      let bytes := readIovecBytes context.space kernel context.iovecs.buffers context.bound
      .returning (BitVec.ofNat 64 bytes.length)
        (kernel.modifyTty context.ttyId fun tty => tty.writeOutput bytes)
  | .nonblockingWritten _ room =>
    let bytes := readIovecBytes context.space kernel context.iovecs.buffers room.count
    .returning (BitVec.ofNat 64 bytes.length)
      (kernel.modifyTty context.ttyId fun tty => tty.writeOutput bytes)

def effect (kernel : KernelData) (context : Context kernel table)
    (choice : Choice kernel context) : Effect :=
  match context, choice with
  | .file context, choice => FileTarget.effect kernel context choice
  | .tty context, choice => TtyTarget.effect kernel context choice

def executeTty {kernel : KernelData} (descriptor : DescriptorContext kernel table) (ttyId : TtyId)
    (target : descriptor.openFile.target = .tty ttyId) (access : WriteAccess descriptor)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) : SysM (BitVec 64) := do
  let some tty := kernel.tty? ttyId | throw (.gap "writev tty target is absent")
  match tty.role with
  | .ordinary => pure ()
  | .master => throw (.gap "writev on a pty master")
  let iovecs ← match ← importUserIovecs vector count.toNat with
    | .failed error => return error.result
    | .empty => return 0
    | .imported iovecs => pure iovecs
  let nonblocking := descriptor.openFile.hasFlag OpenFlags.O_NONBLOCK
  let readablePrefix := iovecsAccessible space kernel .read iovecs.buffers
  let bound := ttyWriteBound nonblocking iovecs.request readablePrefix
  let context : TtyTarget.Context kernel table := { descriptor with
    space, ttyId, tty, targetIsTty := target, writable := access.writable
    iovecs
    readablePrefix, readablePrefix_eq := rfl, bound, bound_eq := rfl }
  let choice ← TtyWriteChoice.read nonblocking context.iovecs.request context.bound
    (fun window =>
      checkIovecsAccess .read iovecs.buffers (min window (readablePrefix + 1)))
  applyEffect (effect kernel (.tty context) choice)

def executeFile {kernel : KernelData} (descriptor : DescriptorContext kernel table)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) : SysM (BitVec 64) := do
  let iovecs ← match ← importUserIovecs vector count.toNat with
    | .failed error => return error.result
    | .empty => return 0
    | .imported iovecs => pure iovecs
  let some file := fileContext? kernel descriptor
    | throw (.gap "writev file metadata is unknown")
  gapOnDeviceNodeOrDevtmpfsFile "writev" file.metadata
  let some fileWritable := OpenFile.writable? file.openFile | return Errno.EBADF.result
  let some fileRange := transferRange? file.openFile.offset iovecs.request
    | return Errno.EINVAL.result
  if file.metadata.kind == .directory then
    return Errno.EISDIR.result
  gapOnDirectTransfer "writev" file
  if let some result ← immutableRefusal? "writev" file.metadata then
    return result
  let context : FileTarget.Context kernel table := { file with
    space
    limit := ← resourceLimit RLIMIT_FSIZE
    credentials := (← getCurrentTask).credentials
    iovecs
    writable := fileWritable.down
    rangeValid := fileRange.down }
  let known := writeIovecKnownContext? kernel context.toTransfer
  match known with
  | some known =>
    if let some result ← known.refusal? file.metadata context.credentials then
      return result
    let context : Context kernel table := .file context
    let choice ← Choice.read kernel context
    applyEffect (effect kernel context choice)
  | none =>
    let transfer := context.toTransfer
    if let some position := writePosition? kernel transfer.file transfer.openFile transfer.position then
      if let some result ← limitRefusal? file.metadata transfer.openFile transfer.limit position
          transfer.iovecs.request then
        return result
    requireUnsealedWrite "writev" file.metadata.seals
    let context : Context kernel table := .file context
    let choice ← Choice.read kernel context
    applyEffect (effect kernel context choice)

end LinuxUser.Syscalls.Files.Writev
