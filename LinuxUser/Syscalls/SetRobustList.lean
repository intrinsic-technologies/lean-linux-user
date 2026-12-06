import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.SetRobustList

def number : BitVec 64 := 273

def execute (head length : BitVec 64) : SysM (BitVec 64) := do
  if length != 24 then return Errno.EINVAL.result
  let caller ← getCurrent
  let _ ← getCurrentTask
  modify fun context => { context with
    kernel := context.kernel.modifyTask caller fun task => { task with robustHead := head } }
  return 0

end LinuxUser.Syscalls.SetRobustList
