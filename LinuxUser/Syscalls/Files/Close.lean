import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.OpenFileRelease

namespace LinuxUser.Syscalls.Files.Close

variable {table : FileTable}

def number : BitVec 64 := 3

structure Arguments where
  descriptor : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32

inductive Choice where
  | complete

namespace Choice

def toAnswers (choice : Choice) : List Answer :=
  match choice with
  | .complete => [.value 0]

def read : SysM Choice := do
  match ← readAnswer with
  | .value 0 => return .complete
  | _ => throw (.input .invalid)

end Choice

def effect (kernel : KernelData) (caller : Task) (context : DescriptorContext kernel table)
    (choice : Choice) : Effect :=
  let kernel := kernel.modifyFileTable caller.fileTable (·.erase context.descriptor)
  let kernel := kernel.releaseOpenFile context.entry.openFileId
  match choice with
  | .complete => .returning 0 kernel

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let some context ← descriptorContext? kernel table arguments.descriptor.toNat
    | return Errno.EBADF.result
  let caller ← getCurrentTask
  let closed := kernel.modifyFileTable caller.fileTable (·.erase context.descriptor)
  if let some reason := closed.pipeReleaseGap? context.entry.openFileId then
    throw (.gap reason)
  let choice ← Choice.read
  applyRelease (effect kernel caller context choice)

end LinuxUser.Syscalls.Files.Close
