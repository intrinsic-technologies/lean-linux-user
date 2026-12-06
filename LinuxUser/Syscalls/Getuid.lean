import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Getuid

def number : BitVec 64 := 102

def execute : SysM (BitVec 64) := do
  return (← getCurrentTask).credentials.uid.toBitVec.zeroExtend 64

end LinuxUser.Syscalls.Getuid
