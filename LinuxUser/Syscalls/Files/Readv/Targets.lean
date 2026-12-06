import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Iovec
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.FileOperations.Types

namespace LinuxUser.Syscalls.Files.Readv

variable {table : FileTable}

structure Context (kernel : KernelData) (table : FileTable) extends FileContext kernel table where
  space : AddressSpace
  iovecs : ImportedIovecs
  readable : OpenFile.Readable toFileContext.toDescriptorContext.openFile
  rangeValid : TransferRangeValid toFileContext.toDescriptorContext.openFile.offset iovecs.request

def Context.toTransfer {kernel : KernelData}
    (context : Context kernel table) : ReadIovecTransferContext := {
  space := context.space
  file := context.toFileContext.file
  kind := context.toFileContext.metadata.kind
  iovecs := context.iovecs
  position := context.openFile.offset }

abbrev Choice (kernel : KernelData) (context : Context kernel table) :=
  TransferChoice .read .current ReadError
    (ReadIovecTransferSuccess kernel context.toTransfer)
    (ReadIovecTransferStopped kernel context.toTransfer)

namespace Choice

def toAnswers {kernel : KernelData} {context : Context kernel table}
    (choice : Choice kernel context) : List Answer :=
  match choice with
  | .failedBeforeTransfer failure => [.error failure.toErrno]
  | .transferred success => [.value success.count.val, .ok]
  | .stoppedDuringTransfer stopped =>
    if faultsAtFirstByte context.iovecs.request stopped.regular.size context.openFile.offset
        stopped.regular.bound then [.value 0, .ok]
    else [.value stopped.copied.val, .error Errno.EFAULT]

def read (kernel : KernelData) (context : Context kernel table)
    (regular : Option (ReadIovecRegularContext kernel context.toTransfer)) :
    SysM (Choice kernel context) := do
  match ← readAnswer with
  | .error error =>
    let some failure := ReadError.ofErrno? error | throw (.input .invalid)
    if failure == .copyFault && regular.any fun regular =>
        faultsAtFirstByte context.iovecs.request regular.size context.openFile.offset
          regular.bound then
      throw (.input .invalid)
    return .failedBeforeTransfer failure
  | .value count =>
    let some regular := regular | throw (.gap "regular-file readv contents are unknown")
    if bounded : count ≤ regular.bound then
      match ← readAnswer with
      | .ok =>
        let zeroAllowed := context.iovecs.request = 0 ∨ regular.size ≤ context.openFile.offset
        if faultsAtFirstByte context.iovecs.request regular.size context.openFile.offset
            regular.bound then
          return .stoppedDuringTransfer ⟨regular, ⟨count, bounded⟩⟩
        let some count := transferCount? count regular.bound zeroAllowed
          | throw (.input .invalid)
        return .transferred ⟨regular, count⟩
      | .error error =>
        if faultsAtFirstByte context.iovecs.request regular.size context.openFile.offset
            regular.bound then throw (.input .invalid)
        if _fault : error = Errno.EFAULT then
          return .stoppedDuringTransfer ⟨regular, ⟨count, bounded⟩⟩
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

end Choice

def effect (kernel : KernelData) (context : Context kernel table)
    (choice : Choice kernel context) : SysM (BitVec 64) :=
  match choice with
  | .failedBeforeTransfer failure => pure failure.toErrno.result
  | .transferred success => do
    let count := success.count.val
    let bytes := readIovecTransferBytes kernel success.regular count
    let some kernel := writeIovecBytes kernel context.iovecs.buffers bytes
      | throw .copyFaultWithinWritablePrefix
    applyEffect (.returning (BitVec.ofNat 64 count) (kernel.setOpenFileOffset
      context.entry.openFileId context.openFile (context.openFile.offset + count)))
  | .stoppedDuringTransfer stopped => do
    let count := stopped.copied.val
    let bytes := readIovecTransferBytes kernel stopped.regular count
    let some kernel := writeIovecBytes kernel context.iovecs.buffers bytes
      | throw .copyFaultWithinWritablePrefix
    if count = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
    else applyEffect (.returning (BitVec.ofNat 64 count) (kernel.setOpenFileOffset
      context.entry.openFileId context.openFile (context.openFile.offset + count)))

def executeFile {kernel : KernelData} (descriptor : DescriptorContext kernel table)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) : SysM (BitVec 64) := do
  let iovecs ← match ← importUserIovecs vector count.toNat with
    | .failed error => return error.result
    | .empty => return 0
    | .imported iovecs => pure iovecs
  let some file := fileContext? kernel descriptor
    | throw (.gap "readv file metadata is unknown")
  gapOnDeviceNodeOrDevtmpfsFile "readv" file.metadata
  let some fileReadable := OpenFile.readable? file.openFile | return Errno.EBADF.result
  let some fileRange := transferRange? file.openFile.offset iovecs.request
    | return Errno.EINVAL.result
  gapOnDirectTransfer "readv" file
  let context : Context kernel table := { file with
    space
    iovecs
    readable := fileReadable.down
    rangeValid := fileRange.down }
  if context.toFileContext.metadata.kind == .directory then
    return Errno.EISDIR.result
  else
    let regular := readIovecRegularContext? kernel context.toTransfer
    if regular.any (·.destinationFollowsSource) then
      throw (.gap "readv into a shared mapping of the file bytes it reads")
    if let some regular := regular then regular.checkDestination
    let choice ← Choice.read kernel context regular
    effect kernel context choice

end LinuxUser.Syscalls.Files.Readv
