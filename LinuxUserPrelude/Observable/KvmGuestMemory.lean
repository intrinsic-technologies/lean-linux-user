import LinuxUser.Kvm.KernelData

namespace LinuxUserPrelude.KvmGuestMemory

open LinuxUser

def GuestRegion (state : KernelState) (vmId : KvmVmId) (vm : LinuxUser.Kvm.Vm)
    (slotNumber : Nat) (slot : LinuxUser.Kvm.MemorySlot) : Prop :=
  state.external.kvm.vms.get? vmId = some vm ∧
    vm.memorySlots.get? slotNumber = some slot ∧ 0 < slot.length

def HostAddress (slot : LinuxUser.Kvm.MemorySlot) (address : Nat) : Prop :=
  ∃ offset, offset < slot.length ∧ address = slot.userspaceAddress + offset

def hostByte (state : KernelState) (spaceId : AddressSpaceId) (address : Nat) : Option UInt8 := do
  let space ← state.external.space? spaceId
  let (_, page, offset) ← space.resolve address
  return state.external.backing.read page offset

def Started (vm : LinuxUser.Kvm.Vm) : Prop :=
  vm.nxRecoveryStarted = true

def ResolvesPage (state : KernelState) (spaceId : AddressSpaceId) (address : Nat)
    (page : BackingStore.PageId) : Prop :=
  ∃ space mapping offset, state.external.space? spaceId = some space ∧
    space.resolve address = some (mapping, page, offset)

def ConfinedAt (initial state : KernelState) (spaceId : AddressSpaceId) (address : Nat) : Prop :=
  ∃ space mapping page, state.external.space? spaceId = some space ∧
    space.mappingAt? address = some mapping ∧ mapping.backing = some page ∧
    mapping.kind = .privateAnonymous ∧ mapping.permissions.read = true ∧
    mapping.permissions.write = true ∧ mapping.permissions.execute = false ∧
    initial.external.backing.nextPage ≤ page ∧
    ∀ otherSpace otherAddress, ResolvesPage state otherSpace otherAddress page →
      otherSpace = spaceId ∧
        otherAddress / BackingStore.pageSize = address / BackingStore.pageSize

def RegionInvariant (initial state : KernelState) : Prop :=
  ∀ vmId vm slotNumber slot, GuestRegion state vmId vm slotNumber slot →
    ∀ address, HostAddress slot address → ConfinedAt initial state vm.space address

def inHostRange (slot : LinuxUser.Kvm.MemorySlot) (address : Nat) : Bool :=
  slot.userspaceAddress ≤ address && address < slot.userspaceAddress + slot.length

def inRanges (vm : LinuxUser.Kvm.Vm) (address : Nat) : Bool :=
  vm.memorySlots.toList.any fun (_, slot) => inHostRange slot address

def hostView (state : KernelState) (vm : LinuxUser.Kvm.Vm) (address : Nat) : Option UInt8 :=
  if inRanges vm address then hostByte state vm.space address else none

def applyStore (view : Nat → Option UInt8) (address : Nat) (bytes : List UInt8) :
    Nat → Option UInt8 :=
  fun target => match view target with
    | none => none
    | some byte =>
      if address ≤ target ∧ target < address + bytes.length then
        some (bytes.getD (target - address) byte)
      else some byte

def vmSpace? (state : KernelState) (vmId : KvmVmId) : Option AddressSpaceId :=
  (state.external.kvm.vms.get? vmId).map (·.space)

def VcpuBlockedInRun (state : KernelState) (vmId : KvmVmId) : Prop :=
  ∃ vcpuId vcpu tid task entry, state.external.kvm.vcpus.get? vcpuId = some vcpu ∧
    vcpu.vm = vmId ∧ state.external.task? tid = some task ∧
    task.phase = .blocked entry (.driver (.kvmRun vcpuId))

end LinuxUserPrelude.KvmGuestMemory
