import LinuxUser.Syscalls.WaitOperations
import LinuxUser.Kvm.Ioctl

namespace LinuxUser.DriverWait

open Syscalls

def operations (tid : Tid) (task : Task) (entry : SyscallEntry) : DriverWait → WaitOperations
  | .kvmRun id =>
    { resume := .inPlace (Kvm.resume tid task entry id)
      interrupt := none
      refusesBlockedWhileSignalPending := false }

end LinuxUser.DriverWait
