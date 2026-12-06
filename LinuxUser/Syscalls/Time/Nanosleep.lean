import LinuxUser.Syscalls.Time.Operations
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Time.Nanosleep

def nanosleepNumber : BitVec 64 := 35

def clockNanosleepNumber : BitVec 64 := 230

def TIMER_ABSTIME : BitVec 32 := 1

structure Arguments where
  clockId : BitVec 32
  flags : BitVec 32
  request : BitVec 64
  remainder : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32, raw.arg3, raw.arg4⟩

def Arguments.nanosleep (raw : RawArguments) : Arguments :=
  ⟨1, 0, raw.arg1, raw.arg2⟩

private def timerClock (id : Int) (absolute : Bool) : SysM (Option Clock) :=
  match id with
  | 0 => return some (if absolute then .realtime else .monotonic)
  | 1 => return some .monotonic
  | 7 => return some .boottime
  | _ =>
    if id == 10 || (12 ≤ id && id ≤ 15) || id ≥ 24 then return none
    else throw (.gap "a sleep on a clock other than realtime, monotonic and boottime")

def execute (arguments : Arguments) : SysM Outcome := do
  let absolute := arguments.flags &&& TIMER_ABSTIME != 0
  let some clock ← timerClock arguments.clockId.toInt absolute
    | return .returns Errno.EINVAL.result
  let some time ← readUserTimeSpec arguments.request | return .returns Errno.EFAULT.result
  if time.seconds.toInt < 0 || !time.valid then return .returns Errno.EINVAL.result
  modifyCurrentTask fun task => { task with restartBlock := none }
  if absolute then
    return ← block (.sleep { deadline := ⟨clock, time.toKtime⟩, slack := 0, remainder := none })
  let deadline ← Time.deadlineIn clock time.toKtime
  let slack := (← getCurrentTask).timerSlack
  block (.sleep { deadline, slack, remainder := some arguments.remainder })

def resume (sleep : Sleep) : SysM Outcome := do
  Time.readExpiry (some sleep.deadline)
  return .returns 0

def interrupt (sleep : Sleep) : SysM Outcome := do
  let some remainder := sleep.remainder | return .returns Errno.ERESTARTNOHAND.result
  if remainder != 0 then
    let now ← Time.readTime sleep.deadline.clock
    let left := sleep.latest - now.toNanoseconds
    if left ≤ 0 then return .returns 0
    let time : TimeSpec := ⟨BitVec.ofInt 64 (left / 1000000000), (left % 1000000000).toNat⟩
    if !(← writeUserBytes remainder time.encode) then return .returns Errno.EFAULT.result
  return .returns Errno.ERESTART_RESTARTBLOCK.result

end LinuxUser.Syscalls.Time.Nanosleep
