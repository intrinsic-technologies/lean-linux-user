import LinuxUser.Kvm.KernelData

namespace LinuxUser.KernelData

def openFileHeldByDriver (s : KernelData) (id : OpenFileId) : Bool :=
  s.openFileHeldByKvm id

def driverWaitHolds (s : KernelData) : DriverWait → List OpenFileId
  | .kvmRun vcpu => (s.kvmVcpuOpenFile? vcpu).toList

def openFileHeldByDriverMapping (s : KernelData) (id : OpenFileId) : Bool :=
  s.openFileHeldByVcpuMapping id

def releaseDriverFile (s : KernelData) (file : OpenFileId) : KernelData :=
  match s.openFiles.openFiles.get? file with
  | some openFile => match openFile.target.testKvmObject with
    | .is (.vm vmId) => s.releaseKvmVmIrqfds vmId
    | .is (.system _) | .is (.vcpu _) | .isNot | .unknown => s
  | none => s

def releaseDriverReferences (s : KernelData) (file : OpenFileId) : KernelData :=
  match s.openFiles.openFiles.get? file with
  | some openFile => match openFile.target.testEventfd with
    | .is _ => (s.releaseEventfdIrqfd file).releaseEventfdIoeventfds file
    | .isNot | .unknown => s
  | none => s

end LinuxUser.KernelData
