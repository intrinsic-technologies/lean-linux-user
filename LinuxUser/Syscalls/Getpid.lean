import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Getpid

def number : BitVec 64 := 39

def execute : SysM (BitVec 64) := do
  let _ ← getProcess
  return BitVec.ofNat 64 (← getCurrentTask).process.val

end LinuxUser.Syscalls.Getpid
