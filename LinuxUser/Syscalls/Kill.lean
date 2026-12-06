import LinuxUser.Syscalls.SendSignal

namespace LinuxUser.Syscalls.Kill

def number : BitVec 64 := 62

private def permitted (sender target : Credentials) : Bool :=
  sender.uid == target.uid || sender.uid == target.suid ||
    sender.euid == target.uid || sender.euid == target.suid || sender.capabilities.kill

inductive ExternalChoice (signal : Nat) (known capableKill : Bool) where
  | present (null : signal = 0)
  | failed (error : Errno)
    (allowed : (error = Errno.ESRCH ∧ known = false) ∨
      (signal > Signal.NSIG ∧ error = Errno.EINVAL) ∨
      (signal ≤ Signal.NSIG ∧ error = Errno.EPERM ∧ capableKill = false))
  deriving DecidableEq

def ExternalChoice.toAnswers {signal : Nat} {known capableKill : Bool} :
    ExternalChoice signal known capableKill → List Answer
  | .present _ => [.value 0]
  | .failed error _ => [.error error]

def ExternalChoice.read? (signal : Nat) (known capableKill : Bool) :
    SysM (Option (ExternalChoice signal known capableKill)) := do
  let choice? : Option (ExternalChoice signal known capableKill) :=
    match ← peekAnswer? with
    | some (.value 0) => if null : signal = 0 then some (.present null) else none
    | some (.error error) =>
      if allowed : (error = Errno.ESRCH ∧ known = false) ∨
          (signal > Signal.NSIG ∧ error = Errno.EINVAL) ∨
          (signal ≤ Signal.NSIG ∧ error = Errno.EPERM ∧ capableKill = false) then
        some (.failed error allowed)
      else none
    | _ => none
  if choice?.isSome then discard readAnswer
  return choice?

def execute (raw : RawArguments) : SysM Outcome := do
  let pid := raw.arg1.setWidth 32
  let signal := (raw.arg2.setWidth 32).toNat
  if pid == BitVec.intMin 32 || pid.toInt ≥ pidMaxLimit then return .returns Errno.ESRCH.result
  if pid.toInt ≤ 0 then throw (.gap "kill of a process group or broadcast")
  let kernel := (← get).kernel
  let sender ← getCurrentTask
  let tid : Tid := ⟨pid.toNat⟩
  let target := kernel.signalGroup? tid
  let some target := target | do
    let known := kernel.externalPid pid.toNat
    if signal == 0 && known && sender.credentials.capabilities.kill then return .returns 0
    if signal != 0 && pid != 1 && known then
      throw (.gap "signalling an external parent")
    match ← ExternalChoice.read? signal known sender.credentials.capabilities.kill with
    | some (.present _) => return .returns 0
    | some (.failed error _) => return .returns error.result
    | none => pure ()
    if signal == 0 then throw (.input .invalid)
    throw (.gap "signalling a PID outside the model")
  let some group := kernel.process? target
    | throw (.invariant "the signalled thread group is missing")
  if signal > Signal.NSIG then return .returns Errno.EINVAL.result
  let receiver := (kernel.task? tid).map fun t => (⟨t.credentials, t.blockedSignals⟩ : ExitedLeader)
  let some receiver := receiver <|> group.exitedLeader | throw (.gap "unknown signal target credentials")
  if sender.process != target && !permitted sender.credentials receiver.credentials then
    if signal == Signal.SIGCONT then throw (.gap "SIGCONT permission for a session")
    return .returns Errno.EPERM.result
  if signal == 0 || group.exitStatus.isSome || group.groupExit.isSome then return .returns 0
  if ← SendSignal.discardInitStop target signal then return .returns 0
  let action ← SendSignal.action group signal
  if ← SendSignal.ignored kernel target (Signal.member receiver.blockedSignals signal) action signal then
    return .returns 0
  if signal < Signal.SIGRTMIN && group.sharedPending.any (·.number == signal) then return .returns 0
  let info ← match ← SendSignal.queueEntry sender sender.process group receiver.credentials.uid signal
      Signal.SI_USER with
    | .error error => return .returns error.result
    | .ok info => pure info
  let bare := Signal.Info.unqueued signal
  let pending := group.sharedPending
  let queue := if info != bare then pending.erase bare ++ [info]
    else if pending.any (·.number == signal) then pending else pending ++ [info]
  let (woken, recipient) := kernel.wakeForSignal target tid signal
  setKernel (woken.modifyProcess target fun p => { p with sharedPending := queue })
  if recipient.isSome && action.handler == Signal.SIG_DFL && Signal.defaultAction signal == .terminate false then
    if target == sender.process then return ← SendSignal.killCaller target signal
    modifyKernel fun s => s.modifyProcess target fun p => { p with groupExit := some (.killed signal false) }
  return .returns 0

end LinuxUser.Syscalls.Kill
