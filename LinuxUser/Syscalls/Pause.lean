import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Pause

def number : BitVec 64 := 34

def execute : SysM Outcome := block .pause

end LinuxUser.Syscalls.Pause
