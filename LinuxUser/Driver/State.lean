import LinuxUser.Kvm

namespace LinuxUser.Driver

structure State where
  kvm : Kvm.State := {}
  nsmRequests : Array (List UInt8) := #[]
  deriving Inhabited

namespace State

def valid (state : State) (spaces : Std.TreeMap AddressSpaceId AddressSpace compare) : Bool :=
  state.kvm.valid spaces && state.nsmRequests.all (·.length ≤ Nsm.requestMax)

def holds (state : State) (file : DriverFile) : Bool :=
  file.kvmObject?.all state.kvm.contains

def insertOpenFileIds (state : State) (used : Std.HashSet OpenFileId) : Std.HashSet OpenFileId :=
  state.kvm.vms.foldl (init := used) fun used _ vm =>
    let used := vm.irqfdRegistrations.foldl (fun used reg => used.insert reg.openFileId) used
    vm.ioeventfds.foldl (·.insert ·) used

end State

end LinuxUser.Driver

namespace LinuxUser.DriverWait

def valid (openFiles : OpenFileTable) : DriverWait → Bool
  | .kvmRun vcpu => Kvm.vcpuFileOpen openFiles vcpu

end LinuxUser.DriverWait
