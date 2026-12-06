import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Transfer
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.FileOperations.Types

namespace LinuxUser.Syscalls.Files.Write

variable {table : FileTable}

namespace FileTarget

structure Context (kernel : KernelData) (table : FileTable)
    extends FileContext kernel table where
  space : AddressSpace
  limit : ResourceLimit
  credentials : Credentials
  buffer : Nat
  request : Nat
  writable : OpenFile.Writable toFileContext.toDescriptorContext.openFile
  rangeValid : TransferRangeValid toFileContext.toDescriptorContext.openFile.offset request

def Context.toTransfer {kernel : KernelData}
    (context : Context kernel table) : WriteTransferContext := {
  space := context.space
  limit := context.limit
  file := context.toFileContext.file
  kind := context.toFileContext.metadata.kind
  openFile := context.toFileContext.toDescriptorContext.openFile
  buffer := context.buffer
  request := context.request
  position := context.openFile.offset
  seals := context.toFileContext.metadata.seals
  maxBytes := context.toFileContext.metadata.maxBytes.toOption }

abbrev Choice (kernel : KernelData) (context : Context kernel table) :=
  TransferChoice .write .current WriteError (WriteTransferSuccess kernel context.toTransfer)
    (WriteTransferStopped kernel context.toTransfer)

end FileTarget

namespace TtyTarget

structure Context (kernel : KernelData) (table : FileTable)
    extends DescriptorContext kernel table where
  space : AddressSpace
  ttyId : TtyId
  tty : Tty
  targetIsTty : toDescriptorContext.openFile.target = .tty ttyId
  writable : OpenFile.Writable toDescriptorContext.openFile
  buffer : Nat
  request : Nat
  readablePrefix : Nat
  readablePrefix_eq : readablePrefix =
    (space.readPrefix kernel.backing .read buffer request).bytes.length
  bound : Nat
  bound_eq : bound = ttyWriteBound (toDescriptorContext.openFile.hasFlag OpenFlags.O_NONBLOCK)
    request readablePrefix

abbrev Choice (kernel : KernelData) (context : Context kernel table) :=
  TtyWriteChoice (context.openFile.hasFlag OpenFlags.O_NONBLOCK) context.request context.bound

end TtyTarget

inductive Context (kernel : KernelData) (table : FileTable) where
  | file (context : FileTarget.Context kernel table)
  | tty (context : TtyTarget.Context kernel table)

def Choice (kernel : KernelData) : Context kernel table → Type
  | .file context => FileTarget.Choice kernel context
  | .tty context => TtyTarget.Choice kernel context

namespace Choice

def toAnswers {kernel : KernelData} {context : Context kernel table}
    (choice : Choice kernel context) : List Answer :=
  match context, choice with
  | .file _, choice => writeTransferAnswers choice
  | .tty _, choice => TtyWriteChoice.toAnswers choice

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
    let bytes := writeTransferBytes kernel context.toTransfer count
    let kernel := kernel.writeFile context.toFileContext.file
      success.regular.effectivePosition bytes
    let kernel := kernel.removeFilePrivileges context.toFileContext.file context.credentials
    .returning (BitVec.ofNat 64 count) (kernel.setOpenFileOffset context.entry.openFileId context.openFile
      (success.regular.effectivePosition + count))
  | .stoppedDuringTransfer stopped =>
    let count := stopped.written.val
    let bytes := writeTransferBytes kernel context.toTransfer count
    let kernel := kernel.writeFile context.toFileContext.file
      stopped.regular.effectivePosition bytes
    let kernel := kernel.removeFilePrivileges context.toFileContext.file context.credentials
    if count = 0 then .returning stopped.error.toErrno.result kernel
    else .returning (BitVec.ofNat 64 count) (kernel.setOpenFileOffset context.entry.openFileId context.openFile
        (stopped.regular.effectivePosition + count))

private def TtyTarget.effect (kernel : KernelData) (context : TtyTarget.Context kernel table) :
    TtyTarget.Choice kernel context → Effect
  | .wouldBlock _ | .nonblockingFull _ _ => .returning Errno.EAGAIN.result kernel
  | .outOfMemory _ => .returning Errno.ENOMEM.result kernel
  | .blocking _ | .nonblockingEmpty _ _ =>
    if context.request ≠ 0 ∧ context.bound = 0 then .returning Errno.EFAULT.result kernel else
    let bytes :=
      (context.space.readPrefix kernel.backing .read context.buffer context.bound).bytes
    .returning (BitVec.ofNat 64 bytes.length)
      (kernel.modifyTty context.ttyId fun tty => tty.writeOutput bytes)
  | .nonblockingWritten _ room =>
    let bytes :=
      (context.space.readPrefix kernel.backing .read context.buffer room.count).bytes
    .returning (BitVec.ofNat 64 bytes.length)
      (kernel.modifyTty context.ttyId fun tty => tty.writeOutput bytes)

def effect (kernel : KernelData) (context : Context kernel table)
    (choice : Choice kernel context) : Effect :=
  match context, choice with
  | .file context, choice => FileTarget.effect kernel context choice
  | .tty context, choice => TtyTarget.effect kernel context choice

def executeTty {kernel : KernelData} (descriptor : DescriptorContext kernel table) (ttyId : TtyId)
    (target : descriptor.openFile.target = .tty ttyId) (access : WriteAccess descriptor)
    (space : AddressSpace) (buffer count : BitVec 64) : SysM Outcome := do
  let some tty := kernel.tty? ttyId | throw (.gap "write tty target is absent")
  match tty.role with
  | .ordinary => pure ()
  | .master => throw (.gap "write on a pty master")
  let nonblocking := descriptor.openFile.hasFlag OpenFlags.O_NONBLOCK
  let readablePrefix :=
    (space.readPrefix kernel.backing .read buffer.toNat
      count.toNat).bytes.length
  let bound := ttyWriteBound nonblocking count.toNat readablePrefix
  let context : TtyTarget.Context kernel table := { descriptor with
    space, ttyId, tty, targetIsTty := target, writable := access.writable
    buffer := buffer.toNat, request := count.toNat
    readablePrefix, readablePrefix_eq := rfl, bound, bound_eq := rfl }
  let choice ← TtyWriteChoice.read nonblocking context.request context.bound
    (fun window => checkUserAccess .read buffer.toNat (min window (readablePrefix + 1)))
  Outcome.returns <$> applyEffect (effect kernel (.tty context) choice)

def executeFile {kernel : KernelData} (descriptor : DescriptorContext kernel table)
    (space : AddressSpace) (buffer count : BitVec 64) : SysM Outcome := do
  let some file := fileContext? kernel descriptor | throw (.gap "write file metadata is unknown")
  gapOnDeviceNodeOrDevtmpfsFile "write" file.metadata
  let some fileWritable := OpenFile.writable? file.openFile | return .returns Errno.EBADF.result
  let some fileRange := transferRange? file.openFile.offset count.toNat
    | return .returns Errno.EINVAL.result
  if file.metadata.kind == .directory then
    return .returns Errno.EISDIR.result
  gapOnDirectTransfer "write" file
  if let some result ← immutableRefusal? "write" file.metadata then
    return .returns result
  let context : FileTarget.Context kernel table := { file with
    space
    limit := ← resourceLimit RLIMIT_FSIZE
    credentials := (← getCurrentTask).credentials
    buffer := buffer.toNat
    request := count.toNat
    writable := fileWritable.down
    rangeValid := fileRange.down }
  let known := writeKnownContext? kernel context.toTransfer
  match known with
  | some known =>
    if let some result ← known.refusal? "write" file.metadata context.credentials then
      return .returns result
    let regular := writeRegularContext? kernel context.toTransfer known
    let choice ← writeTransferChoice "write" .current kernel context.toTransfer file.metadata regular
    Outcome.returns <$> applyEffect (effect kernel (.file context) choice)
  | none =>
    let transfer := context.toTransfer
    if let some position := writePosition? kernel transfer.file transfer.openFile transfer.position then
      if let some result ← limitRefusal? file.metadata transfer.openFile transfer.limit position
          transfer.request then
        return .returns result
    requireUnsealedWrite "write" file.metadata.seals
    checkUserAccess .read buffer.toNat count.toNat
    let choice ← writeTransferChoice "write" .current kernel context.toTransfer file.metadata none
    Outcome.returns <$> applyEffect (effect kernel (.file context) choice)

end LinuxUser.Syscalls.Files.Write
