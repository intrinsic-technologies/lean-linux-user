import LinuxUser.KernelState

namespace LinuxUser.KernelData

abbrev kvm (s : KernelData) : Kvm.State := s.drivers.kvm

def kvmVm? (s : KernelData) (id : KvmVmId) : Option Kvm.Vm := s.kvm.vms.get? id
def kvmVcpu? (s : KernelData) (id : KvmVcpuId) : Option Kvm.Vcpu := s.kvm.vcpus.get? id

def modifyKvmVm (s : KernelData) (id : KvmVmId) (f : Kvm.Vm → Kvm.Vm) : KernelData :=
  { s with drivers.kvm := { s.kvm with vms := s.kvm.vms.modify id f } }

def modifyKvmVcpu (s : KernelData) (id : KvmVcpuId) (f : Kvm.Vcpu → Kvm.Vcpu) : KernelData :=
  { s with drivers.kvm := { s.kvm with vcpus := s.kvm.vcpus.modify id f } }

def kvmVcpuRunning (s : KernelData) (id : KvmVcpuId) : Bool :=
  s.tasks.toList.any fun (_, task) => match task.heldWait with
    | some (.driver (.kvmRun running)) => running == id
    | _ => false

def openFileHeldByVcpuMapping (s : KernelData) (id : OpenFileId) : Bool :=
  (s.openFiles.openFiles.get? id).any fun openFile => match openFile.target.testKvmObject with
    | .is (.vcpu vcpuId) =>
      (s.kvmVcpu? vcpuId).any fun vcpu => (s.kvmVm? vcpu.vm).any fun vm =>
        s.spaces.toList.any fun (_, space) => vcpu.hasMappedPage vm space
    | .is (.system _) | .is (.vm _) | .isNot | .unknown => false

def openFileHeldByKvmRun (s : KernelData) (id : OpenFileId) : Bool :=
  (s.openFiles.openFiles.get? id).any fun openFile => match openFile.target.testKvmObject with
    | .is (.vcpu vcpuId) => s.kvmVcpuRunning vcpuId
    | .is (.system _) | .is (.vm _) | .isNot | .unknown => false

def openFileHeldByKvm (s : KernelData) (id : OpenFileId) : Bool :=
  s.openFileHeldByVcpuMapping id || s.openFileHeldByKvmRun id

def kvmVcpuOpenFile? (s : KernelData) (id : KvmVcpuId) : Option OpenFileId :=
  (s.openFiles.openFiles.toList.find? fun (_, openFile) => match openFile.target.testKvmObject with
    | .is (.vcpu vcpu) => vcpu == id
    | .is (.system _) | .is (.vm _) | .isNot | .unknown => false).map (·.1)

def kvmVmReferenced (s : KernelData) (id : KvmVmId) : Bool :=
  s.openFiles.openFiles.toList.any fun (_, openFile) => match openFile.target.testKvmObject with
    | .is (.vm vmId) => vmId == id
    | .is (.vcpu vcpuId) => (s.kvmVcpu? vcpuId).any (·.vm == id)
    | .is (.system _) | .isNot | .unknown => false

def eventfdHasIrqfd (s : KernelData) (openFileId : OpenFileId) : Bool :=
  s.kvm.vms.toList.any fun (_, vm) =>
    vm.irqfdRegistrations.any fun registration => registration.openFileId == openFileId

def consumeEventfdCounter (s : KernelData) (openFileId : OpenFileId) : BitVec 64 × KernelData :=
  match s.openFiles.openFiles.get? openFileId with
  | some openFile => match openFile.target.testEventfd with
    | .is state =>
      let value := state.readValue
      let state := { state with counter := state.counter - value }
      (value, { s with openFiles := s.openFiles.insert openFileId {
          openFile with target := .eventfd state } })
    | .isNot | .unknown => (0, s)
  | none => (0, s)

def releaseKvmVmIrqfds (s : KernelData) (vmId : KvmVmId) : KernelData :=
  match s.kvmVm? vmId with
  | none => s
  | some vm =>
    let s := vm.irqfdRegistrations.foldl (fun kernel registration =>
      let (value, kernel) := kernel.consumeEventfdCounter registration.openFileId
      if value != 0 then kernel.notifyReady registration.openFileId (Poll.POLLOUT.setWidth 32)
      else kernel) s
    s.modifyKvmVm vmId fun vm => { vm with irqfdRegistrations := [] }

def releaseEventfdIrqfd (s : KernelData) (openFileId : OpenFileId) : KernelData :=
  s.kvm.vms.toList.foldl (fun kernel (vmId, _) =>
    kernel.modifyKvmVm vmId fun vm =>
      let registrations := vm.irqfdRegistrations.filter fun registration =>
        registration.openFileId != openFileId
      { vm with irqfdRegistrations := registrations }) s

def releaseEventfdIoeventfds (s : KernelData) (openFileId : OpenFileId) : KernelData :=
  s.kvm.vms.toList.foldl (fun kernel (vmId, _) =>
    kernel.modifyKvmVm vmId fun vm =>
      { vm with ioeventfds := vm.ioeventfds.filter (· != openFileId) }) s

end LinuxUser.KernelData
