import LinuxUser.FileMode
import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Umask

def number : BitVec 64 := 95

def execute (mask : BitVec 32) : SysM (BitVec 64) := do
  let old ← getFsContext
  let id := (← getCurrentTask).fsContext
  modifyKernel (·.modifyFsContext id ({ · with umask := mask &&& FileMode.S_IRWXUGO }))
  return old.umask.setWidth 64

end LinuxUser.Syscalls.Umask
