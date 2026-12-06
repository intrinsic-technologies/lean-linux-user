import LinuxUser.Syscalls.Monad
import LinuxUser.Syscalls.Memory.Range
import LinuxUser.Driver.Memory

namespace LinuxUser.Syscalls.Memory.Munmap

def number : BitVec 64 := 11

structure Arguments where
  address : BitVec 64
  length : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments where
  address := raw.arg1
  length := raw.arg2

def failureErrnos : List Errno :=
  [Errno.ENOMEM, Errno.EINVAL, Errno.EPERM]

def valid (arguments : Arguments) : Bool :=
  arguments.length != 0 && arguments.address.toNat % BackingStore.pageSize == 0 &&
  arguments.address.toNat + Range.byteLength arguments.length ≤ Range.taskSize

def Arguments.untagged (arguments : Arguments) : Arguments :=
  { arguments with address := arguments.address &&& Range.untagMaskU57 }

def validOnlyUntagged (arguments : Arguments) : Bool :=
  !valid arguments && valid arguments.untagged

def taggedAddress : String :=
  "munmap of an address that is valid only without its tag bits (tagged addresses are not modeled)"

def removesNothing (space : AddressSpace) (arguments : Arguments) : Bool :=
  valid arguments && decide (space.Unmapped (arguments.address.toNat / BackingStore.pageSize)
    (Range.pageCount arguments.length))

def mayFailWith (space : AddressSpace) (arguments : Arguments) (error : Errno) : Bool :=
  !valid arguments || (failureErrnos.contains error && !removesNothing space arguments)

inductive Choice (space : AddressSpace) (arguments : Arguments) where
  | released
  | failed (error : Errno) (allowed : mayFailWith space arguments error = true)

def Choice.toAnswers {space : AddressSpace} {arguments : Arguments}
    (choice : Choice space arguments) : List Answer :=
  match choice with
  | .released => [.value 0]
  | .failed error _ => [.error error]

def Choice.read (space : AddressSpace) (arguments : Arguments) : SysM (Choice space arguments) := do
  match ← readAnswer with
  | .value 0 => return .released
  | .error error =>
    if allowed : mayFailWith space arguments error = true then return .failed error allowed
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

def effect {space : AddressSpace} (kernel : KernelData) (spaceId : AddressSpaceId)
    (arguments : Arguments) (choice : Choice space arguments) : Effect :=
  match choice with
  | .failed error _ =>
    if valid arguments then
      .returning error.result (kernel.modifySpace spaceId
        (·.splitRange (arguments.address.toNat / BackingStore.pageSize)
          (Range.pageCount arguments.length)))
    else .returning Errno.EINVAL.result kernel
  | .released =>
    if valid arguments then
      .returning 0 (kernel.unmapPages spaceId (arguments.address.toNat / BackingStore.pageSize)
        (Range.pageCount arguments.length))
    else .returning Errno.EINVAL.result kernel

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if validOnlyUntagged arguments then throw (.gap taggedAddress)
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  let choice ← Choice.read space arguments
  if valid arguments && choice matches .released &&
      kernel.driverProtects task.space arguments.address.toNat
        (Range.byteLength arguments.length) then
    throw (.gap "munmap of a KVM APIC-access page")
  applyEffect (effect kernel task.space arguments choice)

end LinuxUser.Syscalls.Memory.Munmap
