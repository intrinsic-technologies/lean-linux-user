import LinuxUser.FileTable
import LinuxUser.Kvm.Object
import LinuxUser.Memory.AddressSpace
import Std.Data.TreeMap

namespace LinuxUser.Kvm

structure IrqfdRegistration where
  openFileId : OpenFileId
  gsi : Nat
  deriving DecidableEq, Inhabited

structure MemorySlot where
  guestAddress : Nat
  userspaceAddress : Nat
  length : Nat
  readOnly : Bool
  logsDirtyPages : Bool := false
  deriving DecidableEq, Inhabited

def vcpuIdRatio : Nat := 4

structure HostConfig where
  maxVcpus : Nat
  smm : Bool
  deriving DecidableEq

def HostConfig.kconfigDefault : HostConfig := { maxVcpus := 1024, smm := true }

instance : Inhabited HostConfig := ⟨.kconfigDefault⟩

def HostConfig.maxVcpuIds (host : HostConfig) : Nat := vcpuIdRatio * host.maxVcpus

def HostConfig.memorySlotAddressSpaces (host : HostConfig) : Nat := if host.smm then 2 else 1

structure Vm where
  space : AddressSpaceId
  memorySlotAddressSpaces : Nat
  coalescedMmioPage : BackingStore.PageId
  memorySlots : Std.TreeMap Nat MemorySlot compare := {}
  apicAccessAddress : Option Nat := none
  apicSlotCount : Nat := 0
  apicAccessInhibited : Bool := false
  hasIrqchip : Bool := false
  hasPit : Bool := false
  irqfdRegistrations : List IrqfdRegistration := []
  ioeventfds : List OpenFileId := []
  nxRecoveryStarted : Bool := false
  deriving Inhabited

def Vm.apicTeardown? (vm : Vm) (space : AddressSpaceId) : Option Nat :=
  if space == vm.space && vm.apicSlotCount == vm.memorySlotAddressSpaces then vm.apicAccessAddress
  else none

def vcpuPageCount : Nat := 3

def vcpuPagesSize : Nat := vcpuPageCount * BackingStore.pageSize

def vcpuOwnPageCount : Nat := 2

def coalescedMmioPageOffset : Nat := 2

def runImageSize : Nat := vcpuOwnPageCount * BackingStore.pageSize

structure Vcpu where
  vm : KvmVmId
  vcpuId : Nat
  firstPage : BackingStore.PageId
  waitsForInit : Bool := false
  deriving DecidableEq, Inhabited

def Vcpu.holdsPage (vcpu : Vcpu) (vm : Vm) (page : BackingStore.PageId) : Bool :=
  (vcpu.firstPage ≤ page && page < vcpu.firstPage + vcpuOwnPageCount) ||
    page == vm.coalescedMmioPage

def Vcpu.hasMappedPage (vcpu : Vcpu) (vm : Vm) (space : AddressSpace) : Bool :=
  space.mappings.toList.any fun (_, mapping) => mapping.backing.any (vcpu.holdsPage vm)

structure State where
  vms : Std.TreeMap KvmVmId Vm compare := {}
  vcpus : Std.TreeMap KvmVcpuId Vcpu compare := {}
  nextVm : KvmVmId := ⟨0⟩
  nextVcpu : KvmVcpuId := ⟨0⟩
  deriving Inhabited

def State.holdsPage (state : State) (page : BackingStore.PageId) : Bool :=
  state.vcpus.toList.any fun (_, vcpu) => (state.vms.get? vcpu.vm).any (vcpu.holdsPage · page)

def State.contains (state : State) : Object → Bool
  | .system _ => true
  | .vm id => state.vms.contains id
  | .vcpu id => state.vcpus.contains id

def vcpuFileOpen (openFiles : OpenFileTable) (id : KvmVcpuId) : Bool :=
  openFiles.openFiles.toList.any fun (_, openFile) => match openFile.target.testKvmObject with
    | .is (.vcpu vcpu) => vcpu == id
    | .is (.system _) | .is (.vm _) | .isNot | .unknown => false

def State.valid (state : State) (spaces : Std.TreeMap AddressSpaceId AddressSpace compare) : Bool :=
  state.vms.toList.all (fun (_, vm) =>
    match spaces.get? vm.space with
    | none => false
    | some space => vm.apicAccessAddress.all fun address =>
      address % BackingStore.pageSize == 0 &&
        (space.mappingAt? address).any fun mapping => mapping.kind == .sharedAnonymous) &&
  state.vcpus.toList.all (fun (_, vcpu) => state.vms.contains vcpu.vm)

def State.apicOverlaps (state : State) (space : AddressSpaceId) (address length : Nat) : Bool :=
  length != 0 && state.vms.toList.any fun (_, vm) => vm.space == space &&
    vm.apicAccessAddress.any fun apicAccess =>
      address < apicAccess + BackingStore.pageSize && apicAccess < address + length

end LinuxUser.Kvm
