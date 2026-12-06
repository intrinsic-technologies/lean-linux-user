import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Geteuid

def number : BitVec 64 := 107

def execute : SysM (BitVec 64) := do
  return (← getCurrentTask).credentials.euid.toBitVec.zeroExtend 64

end LinuxUser.Syscalls.Geteuid
