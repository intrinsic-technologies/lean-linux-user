import LinuxUser.Syscalls.Memory.Operations

namespace LinuxUser.Syscalls.Memory.Msync

def number : BitVec 64 := 26

structure Arguments where
  address : BitVec 64
  length : BitVec 64
  flags : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2, raw.arg3.setWidth 32⟩

def MS_ASYNC : BitVec 32 := 1
def MS_INVALIDATE : BitVec 32 := 2
def MS_SYNC : BitVec 32 := 4

def Arguments.roundedLength (arguments : Arguments) : Nat :=
  (arguments.length.toNat + 4095) % 2 ^ 64 / 4096 * 4096

def validate (arguments : Arguments) : Option Errno :=
  if arguments.flags &&& ~~~(MS_ASYNC ||| MS_INVALIDATE ||| MS_SYNC) != 0 ||
      arguments.address.toNat % 4096 != 0 ||
      (arguments.flags &&& MS_ASYNC != 0 && arguments.flags &&& MS_SYNC != 0) then
    some Errno.EINVAL
  else if arguments.address.toNat + arguments.roundedLength ≥ 2 ^ 64 then some Errno.ENOMEM
  else none

def writesBack (kernel : KernelData) (space : AddressSpace) (arguments : Arguments) : Bool :=
  let first := arguments.address.toNat / 4096
  let count := arguments.roundedLength / 4096
  arguments.flags &&& MS_SYNC != 0 && (validate arguments).isNone && count != 0 &&
    space.mappings.toList.any fun (page, mapping) =>
      first ≤ page && page < first + count &&
        match mapping.kind with
        | .sharedFile page _ =>
          !(kernel.fileSystem.metadata.get? page.file).any
            (·.fileSystemType.any (!·.properties.writesBackOnSync))
        | .other => true
        | _ => false

inductive Choice (kernel : KernelData) (space : AddressSpace) (arguments : Arguments) where
  | complete
  | failed (error : Errno) (writesBack : writesBack kernel space arguments = true)

def Choice.toAnswers {kernel : KernelData} {space : AddressSpace} {arguments : Arguments} :
    Choice kernel space arguments → List Answer
  | .complete => [.value 0]
  | .failed error _ => [.error error]

def Choice.read (kernel : KernelData) (space : AddressSpace) (arguments : Arguments) :
    SysM (Choice kernel space arguments) := do
  match ← readAnswer with
  | .value 0 => return .complete
  | .error error =>
    if writes : writesBack kernel space arguments = true then return .failed error writes
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

def effect (kernel : KernelData) (space : AddressSpace) (arguments : Arguments)
    (choice : Choice kernel space arguments) : Effect :=
  if let some error := validate arguments then .returning error.result kernel
  else match choice with
    | .failed error _ => .returning error.result kernel
    | .complete =>
      let first := arguments.address.toNat / 4096
      let count := arguments.roundedLength / 4096
      .returning (if arguments.flags &&& MS_INVALIDATE != 0 &&
            space.lockedPagesIn first (first + count) != 0 then Errno.EBUSY.result
          else if mappedPrefix space first count == count then 0
          else Errno.ENOMEM.result) kernel

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let space ← getAddressSpace
  let kernel := (← get).kernel
  let choice ← Choice.read kernel space arguments
  applyEffect (effect kernel space arguments choice)

end LinuxUser.Syscalls.Memory.Msync
