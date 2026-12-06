import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Time

def readingAnswers (time : TimeSpec) : List Answer :=
  [.value time.seconds.toNat, .value time.nanoseconds]

def readTime (clock : Clock) : SysM TimeSpec := do
  let .value seconds ← readAnswer | throw (.input .invalid)
  let .value nanoseconds ← readAnswer | throw (.input .invalid)
  if seconds ≥ 2 ^ 64 then throw (.input .invalid)
  let time : TimeSpec := ⟨BitVec.ofNat 64 seconds, nanoseconds⟩
  let some state := (← get).kernel.time.observe clock time | throw (.input .invalid)
  setTime state
  return time

def deadlineAfter (milliseconds : Nat) : SysM Deadline := do
  let now ← readTime .monotonic
  if now.seconds.toInt < 0 then throw (.input .invalid)
  return ⟨.monotonic, (now.after (milliseconds * 1000000)).toKtime⟩

def readAtOrAfter (deadline : Deadline) : SysM TimeSpec := do
  let now ← readTime deadline.clock
  if now.toNanoseconds < deadline.nanoseconds then throw (.input .invalid)
  return now

def deadlineIn (clock : Clock) (duration : Int) : SysM Deadline := do
  let now ← readTime clock
  if now.toNanoseconds < 0 then throw (.input .invalid)
  return ⟨clock, min (now.toNanoseconds + duration) Deadline.latest⟩

def readExpiry (deadline : Option Deadline) : SysM Unit := do
  let some deadline := deadline | throw (.input .invalid)
  discard (readAtOrAfter deadline)

end LinuxUser.Syscalls.Time
