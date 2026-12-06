import LinuxUser.Syscalls.Exit

namespace LinuxUser.Syscalls.SendSignal

def discardInitStop (pid : ProcessId) (signal : Nat) : SysM Bool := do
  if signal != Signal.SIGSTOP || pid != .namespaceInit then return false
  let kernel := (← get).kernel
  if !kernel.unkillable pid && kernel.hostFacts.nestedPidNamespace != .known false then return false
  let keep := fun (i : Signal.Info) => i.number != Signal.SIGCONT
  let kernel := kernel.modifyProcess pid fun p => { p with sharedPending := p.sharedPending.filter keep }
  setKernel { kernel with tasks := kernel.tasks.map fun _ t =>
    if t.process == pid then { t with pendingSignals := t.pendingSignals.filter keep } else t }
  return true

def action (group : Process) (signal : Nat) : SysM Signal.Action := do
  if Signal.defaultAction signal == .stop || signal == Signal.SIGCONT then
    throw (.gap "sending a stop or continue signal")
  return if Signal.unblockable signal then {} else group.action signal

def ignored (kernel : KernelData) (pid : ProcessId) (blocked : Bool) (action : Signal.Action)
    (signal : Nat) : SysM Bool := do
  if blocked then return false
  if kernel.unkillable pid && action.handler == Signal.SIG_DFL then return true
  if pid == .namespaceInit && signal == Signal.SIGKILL then
    return !(← kernel.hostFacts.nestedPidNamespace.require .killInitNamespace)
  return action.ignores signal

def chargedEntries (kernel : KernelData) (uid : UserId) : Nat :=
  let queued (entries : List Signal.Info) :=
    (entries.filter fun info => info != Signal.Info.unqueued info.number).length
  let own := kernel.tasks.foldl (fun n _ task =>
    if task.credentials.uid == uid then n + queued task.pendingSignals else n) 0
  kernel.processes.foldl (fun n id process =>
    let users := kernel.tasks.foldl (fun users _ task =>
      if task.process == id then task.credentials.uid :: users else users)
      (process.exitedLeader.toList.map (·.credentials.uid))
    if !users.isEmpty && users.all (· == uid) then n + queued process.sharedPending else n) own

inductive QueueAllocation where
  | allocated
  | failed
  deriving DecidableEq

def QueueAllocation.toAnswers : QueueAllocation → List Answer
  | .allocated => [.ok]
  | .failed => [.error Errno.EAGAIN]

def QueueAllocation.read : SysM QueueAllocation := do
  return if ← readSucceedsOr Errno.EAGAIN then .allocated else .failed

def queueEntry (sender : Task) (senderTgid : ProcessId) (target : Process) (receiver : UserId)
    (signal : Nat) (code : BitVec 32) : SysM (Except Errno Signal.Info) := do
  if signal == Signal.SIGKILL then return .ok (Signal.Info.unqueued signal)
  let override := signal < Signal.SIGRTMIN && code == Signal.SI_USER
  let kernel := (← get).kernel
  let exhausted := !override && (target.limits.limit RLIMIT_SIGPENDING).toOption.any fun limit =>
    chargedEntries kernel receiver ≥ limit.soft.toNat
  unless exhausted do
    if let .allocated ← QueueAllocation.read then
      return .ok (Signal.Info.sent signal senderTgid.val sender.credentials.uid.toNat code)
  if signal ≥ Signal.SIGRTMIN && code == Signal.SI_TKILL then return .error Errno.EAGAIN
  return .ok (Signal.Info.unqueued signal)

def killCaller (pid : ProcessId) (signal : Nat) : SysM Outcome :=
  Exit.fatal pid (.killed signal false)

inductive Delivery where
  | dropped (result : BitVec 64)
  | queued (info : Signal.Info)
  | fatal

def prepare (target : Tid) (receiver : Task) (signal : Nat) (code : BitVec 32) :
    SysM Delivery := do
  let kernel := (← get).kernel
  let sender ← getCurrentTask
  let process ← getProcess
  if receiver.exitWork.isSome then return .dropped 0
  if ← discardInitStop receiver.process signal then return .dropped 0
  let action ← action process signal
  let blocked := Signal.member receiver.blockedSignals signal
  if ← ignored kernel sender.process blocked action signal then return .dropped 0
  if signal < Signal.SIGRTMIN && receiver.pendingSignals.any (·.number == signal) then
    return .dropped 0
  let info ← match ← queueEntry sender sender.process process receiver.credentials.uid signal code with
    | .error error => return .dropped error.result
    | .ok info => pure info
  if kernel.wantsSignal target receiver signal && action.handler == Signal.SIG_DFL &&
      Signal.defaultAction signal == .terminate false then
    return .fatal
  return .queued info

def queue (target : Tid) (info : Signal.Info) : SysM Unit :=
  modifyKernel fun kernel => kernel.modifyTask target fun task =>
    { task with pendingSignals := task.pendingSignals ++ [info] }

def sendFileSizeSignal : SysM Unit := do
  let tid ← getCurrent
  if let .queued info ← prepare tid (← getCurrentTask) Signal.SIGXFSZ Signal.SI_USER then
    queue tid info

end LinuxUser.Syscalls.SendSignal
