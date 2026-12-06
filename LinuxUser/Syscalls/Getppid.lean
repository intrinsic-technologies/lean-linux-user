import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Getppid

def number : BitVec 64 := 110

def execute : SysM (BitVec 64) := do
  let process ← getProcess
  if let some owner := process.parentThread then
    let some parent := (← get).kernel.task? owner | throw (.gap "the parent was reparented")
    return BitVec.ofNat 64 parent.process.val
  let some (.pid parent) := process.externalParent | throw (.gap "the parent's ID is unknown")
  return parent.signExtend 64

end LinuxUser.Syscalls.Getppid
