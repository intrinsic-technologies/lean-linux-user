import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Transfer
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.FileOperations.Types

namespace LinuxUser.Syscalls.Files.Pwrite64

variable {table : FileTable}

structure Context (kernel : KernelData) (table : FileTable) extends FileContext kernel table where
  space : AddressSpace
  limit : ResourceLimit
  credentials : Credentials
  buffer : Nat
  request : Nat
  position : Nat
  writable : OpenFile.Writable toFileContext.toDescriptorContext.openFile
  rangeValid : TransferRangeValid position request

def Context.toTransfer {kernel : KernelData} (context : Context kernel table) : WriteTransferContext := {
  space := context.space
  limit := context.limit
  file := context.toFileContext.file
  kind := context.toFileContext.metadata.kind
  openFile := context.toFileContext.toDescriptorContext.openFile
  buffer := context.buffer
  request := context.request
  position := context.position
  seals := context.toFileContext.metadata.seals
  maxBytes := context.toFileContext.metadata.maxBytes.toOption }

abbrev Choice (kernel : KernelData) (context : Context kernel table) :=
  TransferChoice .write .explicit WriteError (WriteTransferSuccess kernel context.toTransfer)
    (WriteTransferStopped kernel context.toTransfer)

def effect (kernel : KernelData) (context : Context kernel table)
    (choice : Choice kernel context) : Effect :=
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
    .returning (BitVec.ofNat 64 count) kernel
  | .stoppedDuringTransfer stopped =>
    let count := stopped.written.val
    let bytes := writeTransferBytes kernel context.toTransfer count
    let kernel := kernel.writeFile context.toFileContext.file stopped.regular.effectivePosition bytes
    let kernel := kernel.removeFilePrivileges context.toFileContext.file context.credentials
    if count = 0 then .returning stopped.error.toErrno.result kernel
    else .returning (BitVec.ofNat 64 count) kernel

def executeFile {kernel : KernelData} (descriptor : DescriptorContext kernel table)
    (space : AddressSpace) (position : Nat) (buffer count : BitVec 64) : SysM (BitVec 64) := do
  let some rangeValid := transferRange? position count.toNat
    | return Errno.EINVAL.result
  let some file := fileContext? kernel descriptor | throw (.gap "pwrite64 file metadata is unknown")
  gapOnDeviceNodeOrDevtmpfsFile "pwrite64" file.metadata
  let some fileWritable := OpenFile.writable? file.openFile | return Errno.EBADF.result
  if file.metadata.kind == .directory then
    return Errno.EISDIR.result
  gapOnDirectTransfer "pwrite64" file
  if let some result ← immutableRefusal? "pwrite64" file.metadata then
    return result
  let context : Context kernel table := { file with
    space
    limit := ← resourceLimit RLIMIT_FSIZE
    credentials := (← getCurrentTask).credentials
    buffer := buffer.toNat
    request := count.toNat
    position
    writable := fileWritable.down
    rangeValid := rangeValid.down }
  let known := writeKnownContext? kernel context.toTransfer
  match known with
  | some known =>
    if let some result ← known.refusal? "pwrite64" file.metadata context.credentials then
      return result
    let regular := writeRegularContext? kernel context.toTransfer known
    let choice ← writeTransferChoice "pwrite64" .explicit kernel context.toTransfer file.metadata regular
    applyEffect (effect kernel context choice)
  | none =>
    let transfer := context.toTransfer
    if let some position := writePosition? kernel transfer.file transfer.openFile transfer.position then
      if let some result ← limitRefusal? file.metadata transfer.openFile transfer.limit position
          transfer.request then
        return result
    requireUnsealedWrite "pwrite64" file.metadata.seals
    checkUserAccess .read buffer.toNat count.toNat
    let choice ← writeTransferChoice "pwrite64" .explicit kernel context.toTransfer file.metadata none
    applyEffect (effect kernel context choice)

end LinuxUser.Syscalls.Files.Pwrite64
