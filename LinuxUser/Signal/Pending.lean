import LinuxUser.KernelState

namespace LinuxUser.KernelData

def sharedPending (s : KernelData) (task : Task) : List Signal.Info :=
  ((s.process? task.process).map (·.sharedPending)).getD []

def hasUnblockedPending (s : KernelData) (task : Task) : Bool :=
  !(task.unblockedSignals (task.pendingSignals ++ s.sharedPending task)).isEmpty

def sharedForDelivery (s : KernelData) (task : Task) : List Signal.Info :=
  if task.signalPending then s.sharedPending task else []

def deliverableSignals (s : KernelData) (task : Task) : List Signal.Info :=
  task.unblockedSignals ++ task.unblockedSignals (s.sharedForDelivery task)

def wantsSignal (s : KernelData) (tid : Tid) (task : Task) (signal : Nat) : Bool :=
  task.exitWork.isNone && !Signal.member task.blockedSignals signal &&
    (signal == Signal.SIGKILL || s.current == some tid || !task.signalPending)

private def threadsFrom (s : KernelData) (pid : ProcessId) (start : Tid) : List (Tid × Task) :=
  let threads := s.threadsInOrder pid
  let before := fun (member : Tid × Task) => member.1 != start
  threads.dropWhile before ++ threads.takeWhile before

def retireSignalTarget (s : KernelData) (pid : ProcessId) (tid : Tid) : KernelData :=
  if (s.process? pid).bind (·.signalTarget) != some tid then s else
  let next := ((s.threadsFrom pid tid).drop 1).head?.map Prod.fst
  s.modifyProcess pid fun p => { p with signalTarget := next }

def wakeForSignal (s : KernelData) (pid : ProcessId) (suggested : Tid) (signal : Nat) :
    KernelData × Option Tid := Id.run do
  let some group := s.process? pid | return (s, none)
  let wake := fun (k : KernelData) (t : Tid) => k.modifyTask t fun task => { task with sharedSignalWake := true }
  if (s.task? suggested).any (fun t => t.process == pid && s.wantsSignal suggested t signal) then
    return (wake s suggested, some suggested)
  let threads := s.threadsFrom pid (group.signalTarget.getD pid.leaderTid)
  let some (tid, _) := threads.find? (fun (id, t) => s.wantsSignal id t signal) | return (s, none)
  return (wake (s.modifyProcess pid fun p => { p with signalTarget := some tid }) tid, some tid)

def retargetSignals (s : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) : KernelData := Id.run do
  if !task.signalPending then return s
  let mut pending := (s.sharedPending task).foldl (fun bits info => bits ||| Signal.bit info.number) 0 &&& mask
  let mut kernel := s
  for (id, other) in (s.threadsFrom task.process tid).drop 1 do
    if pending == 0 then break
    if other.exitWork.isNone && pending &&& ~~~other.blockedSignals != 0 then
      kernel := kernel.modifyTask id fun t => { t with sharedSignalWake := true }
      pending := pending &&& other.blockedSignals
  return kernel

def setSignalMask (s : KernelData) (tid : Tid) (mask : BitVec 64) : KernelData := Id.run do
  let some task := s.task? tid | return s
  if task.blockedSignals == mask then return s
  let s := s.retargetSignals tid task (mask &&& ~~~task.blockedSignals)
  let task := { task with blockedSignals := mask }
  return s.setTask tid { task with sharedSignalWake := !(task.unblockedSignals (s.sharedPending task)).isEmpty }

end LinuxUser.KernelData
