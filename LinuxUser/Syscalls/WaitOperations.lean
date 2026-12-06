import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls

inductive WaitOperations.Resume where
  | signalOnly (interrupt : SysM Outcome)
  | asCurrent (step : SysM Outcome)
  | inPlace (step : SysM (BitVec 64))

structure WaitOperations where
  resume : WaitOperations.Resume
  interrupt : Option (SysM Outcome)
  refusesBlockedWhileSignalPending : Bool

end LinuxUser.Syscalls
