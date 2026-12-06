import LinuxUser.Nsm
import LinuxUser.NullDevice
import LinuxUser.Kvm.Mapping
import LinuxUser.Kvm.Ioctl
import LinuxUser.Kvm.Release
import LinuxUser.Syscalls.Ioctl.Terminal

namespace LinuxUser.DriverFile

open Syscalls

def read? : DriverFile → Option (TransferRequest → SysM (BitVec 64))
  | .null _ => some fun request => pure (NullDevice.readResult request.position request.count)
  | .kvm _ | .nsm _ => none

def write? : DriverFile → Option (TransferRequest → SysM (BitVec 64))
  | .null _ => some fun request => pure (NullDevice.writeResult request.position request.count)
  | .kvm _ | .nsm _ => none

def transferGap {α : Type} (call : String) : SysM α :=
  throw (.gap (unmodeledTransferReason call))

def llseek (file : DriverFile) : SysM Nat :=
  match file with
  | .nsm _ => throw (.gap "lseek of an NSM descriptor")
  | .null _ => pure 0
  | .kvm _ => throw (.gap "lseek of a KVM descriptor")

def fsync (file : DriverFile) (call : String) : SysM Errno :=
  match file with
  | .null _ | .nsm _ => pure Errno.EINVAL
  | .kvm _ => throw (.gap s!"{call} of a KVM descriptor")

def pollMask (file : DriverFile) (_kernel : KernelData) : Except String (Option (BitVec 16)) :=
  match file with
  | .null _ | .nsm _ | .kvm _ => .ok none

def ioctl (file : DriverFile) (openFile : OpenFile) (request argument : BitVec 64) :
    SysM Outcome :=
  match file with
  | .null _ =>
    if Ioctl.isTerminalQuery request && !openFile.hasFlag Files.OpenFlags.O_PATH then
      return .returns Errno.ENOTTY.result
    else throw (.gap "ioctl on the null device outside the admitted TIOCGWINSZ, TCGETS and TCGETS2 profile")
  | .nsm _ => .returns <$> Nsm.ioctl request argument
  | .kvm (.system _) => .returns <$> Kvm.executeSystem request argument
  | .kvm (.vm id) => .returns <$> Kvm.executeVm id request argument
  | .kvm (.vcpu id) => Kvm.executeVcpu id request argument

def mapping (file : DriverFile) (request : MappingRequest) : SysM (Option DriverMapping) :=
  match file with
  | .kvm (.vcpu id) => some <$> Kvm.vcpuMapping id request
  | .null _ | .nsm _ | .kvm (.system _) | .kvm (.vm _) => pure none

end LinuxUser.DriverFile

namespace LinuxUser.Driver

open Syscalls

def releaseUnheld (space : AddressSpaceId) : SysM Unit :=
  Kvm.releaseUnheld space

end LinuxUser.Driver
