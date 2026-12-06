import LinuxUser.Syscalls.Files.Descriptor

namespace LinuxUser.Syscalls.Files.Dup

variable {table : FileTable}

def number : BitVec 64 := 32

structure Arguments where
  descriptor : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32

abbrev Choice (table : FileTable) (limit : Nat) (descriptorCeiling : Option Nat) :=
  DescriptorReservationChoice table limit descriptorCeiling 0

namespace Choice

def toAnswers {table : FileTable} {limit : Nat} {descriptorCeiling : Option Nat}
    (choice : Choice table limit descriptorCeiling) : List Answer :=
  DescriptorReservationChoice.toAnswers choice

def read (table : FileTable) (limit : Nat) (descriptorCeiling : Option Nat) :
    SysM (Choice table limit descriptorCeiling) :=
  DescriptorReservationChoice.read table limit descriptorCeiling 0

end Choice

def effect (kernel : KernelData) (caller : Task) (context : DescriptorContext kernel table)
    {limit : Nat} {descriptorCeiling : Option Nat} (choice : Choice table limit descriptorCeiling) :
    Effect :=
  match choice with
  | .reserved reservation =>
    let entry := { context.entry with closeOnExec := false }
    let kernel := kernel.modifyFileTable caller.fileTable (·.insert reservation.descriptor entry)
    .returning (BitVec.ofNat 64 reservation.descriptor) kernel
  | .failed failure => .returning failure.error.toErrno.result kernel

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let some context ← descriptorContext? kernel table arguments.descriptor.toNat
    | return Errno.EBADF.result
  let limit ← resourceLimit RLIMIT_NOFILE
  let choice ← Choice.read table limit.soft.toNat kernel.descriptorCeilingNat
  let caller ← getCurrentTask
  applyEffect (effect kernel caller context choice)

end LinuxUser.Syscalls.Files.Dup
