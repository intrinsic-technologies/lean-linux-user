import LinuxUser.KernelState
import LinuxUser.Syscalls.Errno

namespace LinuxUser

def Driver.open : Driver → KernelData → (node : FileId) → DeviceNumber →
    Except String (DriverFile × KernelData)
  | .null, kernel, node, _ => .ok (.null node, kernel)
  | .nsm, kernel, node, _ => .ok (.nsm node, kernel)
  | .kvm, kernel, node, _ =>
    match kernel.hostFacts.kvm.requireExcept .openKvmDevice with
    | .ok _ => .ok (.kvm (.system node), kernel)
    | .error fact => .error fact.reason

def Driver.openErrorAllowed : Driver → Syscalls.Errno → Bool
  | .null, _ | .kvm, _ | .nsm, _ => false

def KernelData.openDevice (kernel : KernelData) (node : FileId) (device : SpecialDevice) :
    Except String (DriverFile × KernelData) :=
  match device with
  | .unknown => .error "open of a device node whose device is unknown"
  | .known kind number =>
    match Driver.registered? kernel.hostFacts.nsmMinor (.known kind number) with
    | some driver => driver.open kernel node number
    | none => .error "open of a device node whose driver is outside the model"

end LinuxUser
