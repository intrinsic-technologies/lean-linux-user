import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Getegid

def number : BitVec 64 := 108

def execute : SysM (BitVec 64) := do
  return (← getCurrentTask).credentials.egid.toBitVec.zeroExtend 64

end LinuxUser.Syscalls.Getegid
