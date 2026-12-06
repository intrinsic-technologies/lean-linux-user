import LinuxUser.Syscalls.Futex
import LinuxUser.Syscalls.Files.Poll

namespace LinuxUser.Syscalls.RestartSyscall

def number : BitVec 64 := 219

def execute : SysM Outcome := do
  match (← getCurrentTask).restartBlock with
  | none => return .returns Errno.EINTR.result
  | some (.sleep sleep) => block (.sleep sleep)
  | some (.poll wait) => Files.Poll.restart wait
  | some (.futex wait) =>
    modifyCurrentTask fun task => { task with restartBlock := none }
    Futex.restart wait
  | some _ => throw (.gap "a restart block that no call saves")

end LinuxUser.Syscalls.RestartSyscall
