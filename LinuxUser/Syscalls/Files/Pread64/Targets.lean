import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Transfer
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.FileOperations.Types

namespace LinuxUser.Syscalls.Files.Pread64

variable {table : FileTable}

structure Context (kernel : KernelData) (table : FileTable) extends FileContext kernel table where
  space : AddressSpace
  buffer : Nat
  request : Nat
  position : Nat
  readable : OpenFile.Readable toFileContext.toDescriptorContext.openFile
  rangeValid : TransferRangeValid position request

def Context.toTransfer {kernel : KernelData} (context : Context kernel table) : ReadTransferContext := {
  space := context.space
  file := context.toFileContext.file
  kind := context.toFileContext.metadata.kind
  buffer := context.buffer
  request := context.request
  position := context.position }

abbrev Choice (kernel : KernelData) (context : Context kernel table) :=
  TransferChoice .read .explicit ReadError (ReadTransferSuccess kernel context.toTransfer)
    (ReadTransferStopped kernel context.toTransfer)

def effect (kernel : KernelData) (context : Context kernel table)
    (choice : Choice kernel context) : SysM (BitVec 64) :=
  match choice with
  | .failedBeforeTransfer failure => pure failure.toErrno.result
  | .transferred success => do
    let bytes := readTransferBytes kernel success.regular success.count.val
    let some kernel := kernel.copyToUser context.buffer bytes
      | throw .copyFaultWithinWritablePrefix
    applyEffect (.returning (BitVec.ofNat 64 success.count.val) kernel)
  | .stoppedDuringTransfer stopped => do
    let count := stopped.copied.val
    let bytes := readTransferBytes kernel stopped.regular count
    let some kernel := kernel.copyToUser context.buffer bytes
      | throw .copyFaultWithinWritablePrefix
    if count = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
    else applyEffect (.returning (BitVec.ofNat 64 count) kernel)

def executeFile {kernel : KernelData} (descriptor : DescriptorContext kernel table)
    (space : AddressSpace) (position : Nat) (buffer count : BitVec 64) : SysM (BitVec 64) := do
  let some rangeValid := transferRange? position count.toNat
    | return Errno.EINVAL.result
  let some file := fileContext? kernel descriptor | throw (.gap "pread64 file metadata is unknown")
  gapOnDeviceNodeOrDevtmpfsFile "pread64" file.metadata
  let some fileReadable := OpenFile.readable? file.openFile | return Errno.EBADF.result
  gapOnDirectTransfer "pread64" file
  let context : Context kernel table := { file with
    space
    buffer := buffer.toNat
    request := count.toNat
    position
    readable := fileReadable.down
    rangeValid := rangeValid.down }
  if context.toFileContext.metadata.kind == .directory then
    return Errno.EISDIR.result
  else
    let regular := readRegularContext? kernel context.toTransfer
    if regular.any (·.destinationFollowsSource) then
      throw (.gap "pread64 into a shared mapping of the file bytes it reads")
    match regular with
    | some regular => regular.checkDestination
    | none => checkUserAccess .write buffer.toNat count.toNat
    let choice ← readTransferChoice "pread64" .explicit kernel context.toTransfer regular
    effect kernel context choice

end LinuxUser.Syscalls.Files.Pread64
