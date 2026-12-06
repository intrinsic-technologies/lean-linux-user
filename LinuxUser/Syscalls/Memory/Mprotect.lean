import LinuxUser.Syscalls.Memory.Operations
import LinuxUser.Driver.Memory

namespace LinuxUser.Syscalls.Memory.Mprotect

def number : BitVec 64 := 10

structure Arguments where
  address : BitVec 64
  length : BitVec 64
  protection : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2, raw.arg3⟩

def PROT_SEM : BitVec 64 := 0x8
def PROT_GROWSDOWN : BitVec 64 := 0x01000000
def PROT_GROWSUP : BitVec 64 := 0x02000000

def Arguments.permissions (arguments : Arguments) : AddressSpace.Permissions :=
  protectionPermissions arguments.protection

def Arguments.grows (arguments : Arguments) (direction : BitVec 64) : Bool :=
  arguments.protection &&& direction != 0

def validate (arguments : Arguments) : Option Errno :=
  if (arguments.grows PROT_GROWSDOWN && arguments.grows PROT_GROWSUP) || arguments.address.toNat % BackingStore.pageSize != 0 then
    some Errno.EINVAL
  else if arguments.length == 0 then none
  else if arguments.address.toNat + Range.byteLength arguments.length ≥ 2 ^ 64 then some Errno.ENOMEM
  else if arguments.protection &&& ~~~(PROT_READ ||| PROT_WRITE ||| PROT_EXEC ||| PROT_SEM |||
      PROT_GROWSDOWN ||| PROT_GROWSUP) != 0 then some Errno.EINVAL
  else none

def failureErrnos : List Errno :=
  [Errno.ENOMEM, Errno.EACCES, Errno.EINVAL, Errno.EPERM]

def mayFailWith (arguments : Arguments) (error : Errno) : Bool :=
  (validate arguments).isSome || arguments.length == 0 || failureErrnos.contains error

def availablePages (space : AddressSpace) (arguments : Arguments) : Nat :=
  mappedPrefix space (arguments.address.toNat / BackingStore.pageSize) (Range.pageCount arguments.length)
    (·.mayTake arguments.permissions)

def protect (kernel : KernelData) (spaceId : AddressSpaceId) (arguments : Arguments) (pages : Nat) : KernelData :=
  let first := arguments.address.toNat / BackingStore.pageSize
  kernel.modifySpace spaceId (·.protectPages first pages arguments.permissions)

def effect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments)
    (choice : RangeChoice (availablePages space arguments) (mayFailWith arguments)) : Effect :=
  if let some error := validate arguments then .returning error.result kernel
  else if arguments.length == 0 then .returning 0 kernel
  else match choice with
    | .failed error processed _ =>
      let changed := protect kernel spaceId arguments processed.val
      let changed := if error == Errno.ENOMEM || error == Errno.EINVAL then
          changed.modifySpace spaceId (·.splitRange (arguments.address.toNat / BackingStore.pageSize)
            (Range.pageCount arguments.length))
        else changed
      .returning error.result changed
    | .complete =>
      let pages := availablePages space arguments
      let mapped := mappedPrefix space (arguments.address.toNat / BackingStore.pageSize) (Range.pageCount arguments.length)
      .returning (if pages == Range.pageCount arguments.length then 0
          else if pages < mapped then Errno.EACCES.result else Errno.ENOMEM.result)
        (protect kernel spaceId arguments pages)

def reachesNoExecFile (kernel : KernelData) (space : AddressSpace) (arguments : Arguments) :
    Bool :=
  let first := arguments.address.toNat / BackingStore.pageSize
  let stop := first + Range.pageCount arguments.length
  space.regions.toList.any fun (start, region) =>
    start < stop && first < start + region.pageCount &&
      (region.kind.filePage?.bind (kernel.fileSystem.metadata.get? ·.file)).any (·.noExecMount)

def supported (space : AddressSpace) (arguments : Arguments) : Bool :=
  let start := arguments.address.toNat / BackingStore.pageSize
  let stop := start + Range.pageCount arguments.length
  (validate arguments).isSome || arguments.length == 0 ||
    (!arguments.grows PROT_GROWSDOWN && !arguments.grows PROT_GROWSUP &&
      space.mappings.toList.all fun (page, mapping) =>
        page < start || stop ≤ page || mapping.kind.anonymous || mapping.kind.filePage?.isSome ||
          mapping.kind == .elfImage)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  if (validate arguments).isNone && arguments.length != 0 &&
      kernel.driverProtects task.space arguments.address.toNat
        (Range.byteLength arguments.length) then
    throw (.gap "mprotect of a KVM APIC-access page")
  if (validate arguments).isNone && arguments.length != 0 && arguments.permissions.execute &&
      reachesNoExecFile kernel space arguments then
    throw (.gap "mprotect PROT_EXEC of a file on a noexec mount")
  if !supported space arguments then throw .unsupported
  let choice ← RangeChoice.read (availablePages space arguments) (mayFailWith arguments)
  applyEffect (effect kernel task.space space arguments choice)

end LinuxUser.Syscalls.Memory.Mprotect
