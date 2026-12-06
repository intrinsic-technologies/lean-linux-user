import LinuxUser.Kvm.KernelData

namespace LinuxUser.KernelData

def driverWaitsOnEventfd (s : KernelData) (openFileId : OpenFileId) : Bool :=
  s.eventfdHasIrqfd openFileId

def driverTakesEventfdWake (s : KernelData) (openFileId : OpenFileId) : KernelData :=
  (s.consumeEventfdCounter openFileId).2

end LinuxUser.KernelData
