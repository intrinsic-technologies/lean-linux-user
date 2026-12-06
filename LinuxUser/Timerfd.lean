import LinuxUser.Poll

namespace LinuxUser.Timerfd

inductive Timer where
  | idle
  | armed (deadline : Deadline)
  | expired (deadline : Deadline)
  deriving DecidableEq

structure State where
  interval : Nat := 0
  timer : Timer := .idle
  deriving DecidableEq

def State.readiness (state : State) : BitVec 16 :=
  if state.timer matches .expired _ then Poll.POLLIN else 0

def addSafe (time duration : Int) : Int :=
  min (time + duration) KTIME_MAX

def forward (deadline now : Int) (interval : Nat) : Nat × Int :=
  let whole := ((now - deadline) / interval).toNat
  (whole + 1, addSafe (deadline + whole * interval) interval)

def longestTick : Nat := 10000000

end LinuxUser.Timerfd
