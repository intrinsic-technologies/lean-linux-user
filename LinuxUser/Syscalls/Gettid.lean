import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Gettid

def number : BitVec 64 := 186

def execute : SysM (BitVec 64) := do
  return BitVec.ofNat 64 (← getCurrent).val

end LinuxUser.Syscalls.Gettid
