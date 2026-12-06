import LinuxUser.Step

namespace LinuxUser.Syscalls

inductive Outcome where
  | returns (value : BitVec 64)
  | restores (context : Machine.ThreadContext) (fpstate : BitVec 64)
  | executes (entry stackPointer : Nat)
  | exits
  | blocked
  deriving DecidableEq, Inhabited

structure Effect where
  value : BitVec 64
  kernel : KernelData

def Effect.returning (value : BitVec 64) (kernel : KernelData) : Effect :=
  { value, kernel }

structure Result where
  outcome : Outcome
  kernel : KernelData
  events : List Event := []

def Effect.toResult (effect : Effect) : Result :=
  { outcome := .returns effect.value, kernel := effect.kernel }

end LinuxUser.Syscalls
