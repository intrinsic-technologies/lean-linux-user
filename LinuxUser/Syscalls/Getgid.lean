import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Getgid

def number : BitVec 64 := 104

def execute : SysM (BitVec 64) := do
  return (← getCurrentTask).credentials.gid.toBitVec.zeroExtend 64

end LinuxUser.Syscalls.Getgid
