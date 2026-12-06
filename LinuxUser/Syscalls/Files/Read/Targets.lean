import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Transfer
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.FileOperations.Types

namespace LinuxUser.Syscalls.Files.Read

variable {table : FileTable}

namespace FileTarget

structure Context (kernel : KernelData) (table : FileTable)
    extends FileContext kernel table where
  space : AddressSpace
  buffer : Nat
  request : Nat
  readable : OpenFile.Readable toFileContext.toDescriptorContext.openFile
  rangeValid : TransferRangeValid toFileContext.toDescriptorContext.openFile.offset request

def Context.toTransfer {kernel : KernelData}
    (context : Context kernel table) : ReadTransferContext := {
  space := context.space
  file := context.toFileContext.file
  kind := context.toFileContext.metadata.kind
  buffer := context.buffer
  request := context.request
  position := context.openFile.offset }

abbrev Choice (kernel : KernelData) (context : Context kernel table) :=
  TransferChoice .read .current ReadError (ReadTransferSuccess kernel context.toTransfer)
    (ReadTransferStopped kernel context.toTransfer)

end FileTarget

namespace TtyTarget

structure Context (kernel : KernelData) (table : FileTable)
    extends DescriptorContext kernel table where
  space : AddressSpace
  ttyId : TtyId
  tty : Tty
  targetIsTty : toDescriptorContext.openFile.target = .tty ttyId
  readable : OpenFile.Readable toDescriptorContext.openFile
  buffer : Nat
  request : Nat
  line : List UInt8
  available_spec : request = 0 ∨ tty.availableInput? = some line
  writablePrefix : Nat
  writablePrefix_eq : writablePrefix =
    (space.readPrefix kernel.backing .write buffer request).bytes.length
  bound : Nat
  bound_eq : bound = transferBound request line.length writablePrefix

end TtyTarget

inductive Context (kernel : KernelData) (table : FileTable) where
  | file (context : FileTarget.Context kernel table)
  | tty (context : TtyTarget.Context kernel table)

def Choice (kernel : KernelData) : Context kernel table → Type
  | .file context => FileTarget.Choice kernel context
  | .tty _ => Unit

namespace Choice

def toAnswers {kernel : KernelData} {context : Context kernel table}
    (choice : Choice kernel context) : List Answer :=
  match context, choice with
  | .file _, choice => readTransferAnswers choice
  | .tty _, _ => []

end Choice

private def FileTarget.effect (kernel : KernelData) (context : FileTarget.Context kernel table)
    (choice : FileTarget.Choice kernel context) : SysM (BitVec 64) :=
  match choice with
  | .failedBeforeTransfer failure => pure failure.toErrno.result
  | .transferred success => do
    let count := success.count.val
    let bytes := readTransferBytes kernel success.regular count
    let some kernel := kernel.copyToUser context.buffer bytes
      | throw .copyFaultWithinWritablePrefix
    applyEffect (.returning (BitVec.ofNat 64 count) (kernel.setOpenFileOffset context.entry.openFileId context.openFile
      (context.openFile.offset + count)))
  | .stoppedDuringTransfer stopped => do
    let count := stopped.copied.val
    let bytes := readTransferBytes kernel stopped.regular count
    let some kernel := kernel.copyToUser context.buffer bytes
      | throw .copyFaultWithinWritablePrefix
    if count = 0 then applyEffect (.returning Errno.EFAULT.result kernel)
    else applyEffect (.returning (BitVec.ofNat 64 count) (kernel.setOpenFileOffset context.entry.openFileId context.openFile (context.openFile.offset + count)))

private def TtyTarget.effect (kernel : KernelData) (context : TtyTarget.Context kernel table)
    (_choice : Unit) : SysM (BitVec 64) := do
  let chunkSize := 64
  let dequeuedCount := transferBound context.request context.line.length
    ((context.bound / chunkSize + 1) * chunkSize)
  let some (dequeued, tty) := context.tty.readInput context.request dequeuedCount
    | throw (.gap "tty read would block")
  let copied := dequeued.take context.bound
  let some kernel := kernel.copyToUser context.buffer copied
    | throw .copyFaultWithinWritablePrefix
  let result := if copied.isEmpty && !dequeued.isEmpty then Errno.EFAULT.result
    else BitVec.ofNat 64 copied.length
  applyEffect (.returning result (kernel.modifyTty context.ttyId fun _ => tty))

def effect (kernel : KernelData) (context : Context kernel table)
    (choice : Choice kernel context) : SysM (BitVec 64) :=
  match context, choice with
  | .file context, choice => FileTarget.effect kernel context choice
  | .tty context, choice => TtyTarget.effect kernel context choice

def executeTty {kernel : KernelData} (descriptor : DescriptorContext kernel table) (ttyId : TtyId)
    (target : descriptor.openFile.target = .tty ttyId) (access : ReadAccess descriptor)
    (space : AddressSpace) (buffer count : BitVec 64) : SysM Outcome := do
  let some tty := kernel.tty? ttyId | throw (.gap "read tty target is absent")
  match tty.role with
  | .ordinary => pure ()
  | .master => throw (.gap "read on a pty master")
  let termios := tty.termiosOrAssumed
  if !termios.canonical then
    let minimum := termios.controlCharacter Tty.Termios.VMIN
    if termios.localFlags &&& Tty.Termios.EXTPROC != 0 ||
        termios.controlCharacter Tty.Termios.VTIME != 0 || 1 < minimum then
      throw (.gap "tty read in a non-canonical mode other than VMIN 0 or 1 with VTIME 0")
    if count.toNat != 0 && tty.availableInput?.isNone && minimum == 0 then return .returns 0
  if count.toNat != 0 && tty.availableInput?.isNone &&
      descriptor.openFile.hasFlag OpenFlags.O_NONBLOCK then
    return .returns Errno.EAGAIN.result
  let lineWithProof : { line : List UInt8 //
      count.toNat = 0 ∨ tty.availableInput? = some line } ←
    if zero : count.toNat = 0 then pure ⟨[], .inl zero⟩
    else match available : tty.availableInput? with
      | some line => pure ⟨line, .inr available⟩
      | none => throw (.gap "tty read would block")
  let line := lineWithProof.val
  checkUserAccess .write buffer.toNat
    (transferBound count.toNat line.length count.toNat)
  let writablePrefix :=
    (space.readPrefix kernel.backing .write buffer.toNat
      count.toNat).bytes.length
  let bound := transferBound count.toNat line.length writablePrefix
  if !tty.canonical && bound < transferBound count.toNat line.length count.toNat then
    throw (.gap "a non-canonical tty read whose copy faults")
  let context : TtyTarget.Context kernel table := { descriptor with
    space, ttyId, tty, targetIsTty := target
    readable := access.readable
    buffer := buffer.toNat, request := count.toNat
    line, available_spec := lineWithProof.property
    writablePrefix, writablePrefix_eq := rfl
    bound, bound_eq := rfl }
  Outcome.returns <$> effect kernel (.tty context) ()

def executeFile {kernel : KernelData} (descriptor : DescriptorContext kernel table)
    (space : AddressSpace) (buffer count : BitVec 64) : SysM Outcome := do
  let some file := fileContext? kernel descriptor | throw (.gap "read file metadata is unknown")
  gapOnDeviceNodeOrDevtmpfsFile "read" file.metadata
  let some fileReadable := OpenFile.readable? file.openFile | return .returns Errno.EBADF.result
  let some fileRange := transferRange? file.openFile.offset count.toNat
    | return .returns Errno.EINVAL.result
  gapOnDirectTransfer "read" file
  let context : FileTarget.Context kernel table := { file with
    space
    buffer := buffer.toNat
    request := count.toNat
    readable := fileReadable.down
    rangeValid := fileRange.down }
  if context.toFileContext.metadata.kind == .directory then
    return .returns Errno.EISDIR.result
  else
    let regular := readRegularContext? kernel context.toTransfer
    if regular.any (·.destinationFollowsSource) then
      throw (.gap "read into a shared mapping of the file bytes it reads")
    match regular with
    | some regular => regular.checkDestination
    | none => checkUserAccess .write buffer.toNat count.toNat
    let choice ← readTransferChoice "read" .current kernel context.toTransfer regular
    Outcome.returns <$> effect kernel (.file context) choice

end LinuxUser.Syscalls.Files.Read
