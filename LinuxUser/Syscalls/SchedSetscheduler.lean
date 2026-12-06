import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.SchedSetscheduler

def number : BitVec 64 := 144

structure Arguments where
  pid : BitVec 32
  policy : BitVec 32
  param : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32, raw.arg3⟩

def SCHED_RESET_ON_FORK : BitVec 32 := 0x40000000
def SCHED_EXT : Nat := 7
def maxRealtimePriority : Nat := 99
def RLIMIT_NICE : Nat := 13
def RLIMIT_RTPRIO : Nat := 14

private def softLimit (resource : Nat) : SysM Nat := do
  let limit ← ((← getProcess).limits.limit resource).require
    (.resourceLimit "sched_setscheduler" resource)
  return limit.soft.toNat

private def permitted (caller target : Task) (policy : SchedulingPolicy)
    (priority : Nat) (resetOnFork : Bool) : SysM Bool := do
  if caller.credentials.capabilities.sysNice then return true
  if caller.credentials.euid != target.credentials.uid &&
      caller.credentials.euid != target.credentials.euid then return false
  if target.schedAttrs.resetOnFork && !resetOnFork then return false
  if policy.realtime &&
      (policy != target.schedAttrs.policy || priority > target.schedAttrs.priority) then
    let limit ← softLimit RLIMIT_RTPRIO
    if policy != target.schedAttrs.policy && limit == 0 then return false
    if priority > target.schedAttrs.priority && priority > limit then return false
  if target.schedAttrs.policy == .idle && policy != .idle then
    let limit ← softLimit RLIMIT_NICE
    if target.schedAttrs.nice < -20 || target.schedAttrs.nice > 19 then
      throw (.gap "sched_setscheduler invalid initial nice value")
    if (20 - target.schedAttrs.nice).toNat > limit then return false
  return true

def changesNothing (current : SchedulingAttributes) (policy : SchedulingPolicy)
    (priority : Nat) : Bool :=
  policy == current.policy && (policy == .idle || (policy.realtime && priority == current.priority))

def failureErrnos (policy : SchedulingPolicy) (comparesCapabilities unchanged : Bool) :
    List Errno :=
  (if (policy.realtime && !unchanged) || comparesCapabilities then [Errno.EPERM] else []) ++
    (if unchanged then [] else [Errno.EBUSY])

inductive Choice (policy : SchedulingPolicy) (comparesCapabilities unchanged : Bool) where
  | admitted
  | denied (error : Errno)
      (allowed : (failureErrnos policy comparesCapabilities unchanged).contains error = true)
  deriving DecidableEq

def Choice.toAnswers {policy : SchedulingPolicy} {comparesCapabilities unchanged : Bool} :
    Choice policy comparesCapabilities unchanged → List Answer
  | .admitted => [.value 0]
  | .denied error _ => [.error error]

def Choice.read (policy : SchedulingPolicy) (comparesCapabilities unchanged : Bool) :
    SysM (Choice policy comparesCapabilities unchanged) := do
  match ← readAnswer with
  | .error error =>
    if allowed : (failureErrnos policy comparesCapabilities unchanged).contains error = true then
      return .denied error allowed
    else throw (.input .invalid)
  | .value 0 => return .admitted
  | _ => throw (.input .invalid)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.policy.toInt < 0 || arguments.pid.toInt < 0 || arguments.param == 0 then
    return Errno.EINVAL.result
  let some bytes ← readUserBytes arguments.param 4 | return Errno.EFAULT.result
  let caller ← getCurrentTask
  let targetId ← if arguments.pid == 0 then getCurrent else pure ⟨arguments.pid.toNat⟩
  let some target := (← get).kernel.task? targetId
    | throw (.gap "sched_setscheduler unrepresented target")
  if target.process != caller.process then throw (.gap "sched_setscheduler another process")
  let resetOnFork := arguments.policy &&& SCHED_RESET_ON_FORK != 0
  let policyNumber := (arguments.policy &&& ~~~SCHED_RESET_ON_FORK).toNat
  if policyNumber == SCHED_EXT then throw (.gap "SCHED_EXT")
  let some policy := SchedulingPolicy.ofNumber policyNumber | return Errno.EINVAL.result
  let requested := littleEndian bytes
  if requested > maxRealtimePriority || policy.realtime != (requested != 0) then return Errno.EINVAL.result
  if !(← permitted caller target policy requested resetOnFork) then return Errno.EPERM.result
  match ← Choice.read policy
      (targetId != (← getCurrent) && !caller.credentials.capabilities.sysNice)
      (changesNothing target.schedAttrs policy requested) with
  | .denied error _ => return error.result
  | .admitted =>
    modifyKernel fun kernel => kernel.modifyTask targetId fun task =>
      { task with
        schedAttrs := { task.schedAttrs with policy, priority := requested, resetOnFork }
        timerSlack := if policy.realtime then 0
          else if task.timerSlack == 0 then task.defaultTimerSlack else task.timerSlack }
    return 0

end LinuxUser.Syscalls.SchedSetscheduler
