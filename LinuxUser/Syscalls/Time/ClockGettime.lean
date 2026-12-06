import LinuxUser.Syscalls.Time.Operations
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Time.ClockGettime

def number : BitVec 64 := 228

structure Arguments where
  clockId : BitVec 32
  address : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2⟩

private def readClock (id : Nat) : SysM (Option Clock) := do
  match id with
  | 0 => return some .realtime
  | 1 => return some .monotonic
  | 2 =>
    let _ ← getProcess
    return some (.processCpu (← getCurrentTask).process)
  | 3 => return some (.threadCpu (← getCurrent))
  | 4 => return some .monotonicRaw
  | 5 => return some .realtimeCoarse
  | 6 => return some .monotonicCoarse
  | 7 => return some .boottime
  | 8 => return some .realtimeAlarm
  | 9 => return some .boottimeAlarm
  | 11 => return some .tai
  | _ => return none

def alwaysPresent (clock : Clock) : Bool :=
  clock == .realtime || clock == .monotonic || clock == .boottime

inductive Choice (clock : Clock) where
  | reading (time : TimeSpec) (allowed : clock.mayRead time = true)
  | unavailable (optional : alwaysPresent clock = false)
  deriving DecidableEq

def Choice.toAnswers {clock : Clock} : Choice clock → List Answer
  | .reading time _ => Time.readingAnswers time
  | .unavailable _ => [.error Errno.EINVAL]

def Choice.read (clock : Clock) : SysM (Choice clock) := do
  match ← readLeadingError? (strict := true)
      fun error => alwaysPresent clock = false ∧ error = Errno.EINVAL with
  | some ⟨_, missing⟩ => return .unavailable missing.1
  | none =>
    let time ← readTime clock
    if allowed : clock.mayRead time = true then return .reading time allowed
    throw (.input .invalid)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.clockId.toInt < 0 then
    throw (.gap "clock_gettime: encoded CPU and descriptor-backed clocks")
  let id := arguments.clockId.toNat
  if 16 ≤ id && id ≤ 23 then
    throw (.gap "clock_gettime: auxiliary clocks")
  let some clock ← readClock id | return Errno.EINVAL.result
  let previous := (← get).kernel.time.observations.get? clock
  let .reading time _ ← Choice.read clock | return Errno.EINVAL.result
  match clock with
  | .threadCpu _ =>
    let task ← getCurrentTask
    let sample := ((← get).kernel.time.observations.get? (.processCpu task.process)).map TimeSpec.cpuNanoseconds
    let delta := time.cpuNanoseconds - (previous.map TimeSpec.cpuNanoseconds).getD 0
    modifyKernel fun k => k.modifyProcess task.process fun p =>
      let sum := p.observedThreadCpuNanoseconds + delta
      let since := if sample == task.processCpuSample then delta else 0
      { p with observedThreadCpuNanoseconds := sum, cpuFloor := max sum (p.cpuFloor + since) }
    modifyCurrentTask fun t => { t with processCpuSample := sample }
  | .processCpu pid =>
    if time.cpuNanoseconds < (← getProcess).cpuFloor then throw (.input .invalid)
    modifyKernel fun k => k.modifyProcess pid fun p => { p with cpuFloor := time.cpuNanoseconds }
  | _ => pure ()
  return if ← writeUserBytes arguments.address time.encode then 0 else Errno.EFAULT.result

end LinuxUser.Syscalls.Time.ClockGettime
