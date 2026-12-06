import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.SchedYield

def number : BitVec 64 := 24

def execute : SysM (BitVec 64) := return 0

end LinuxUser.Syscalls.SchedYield
