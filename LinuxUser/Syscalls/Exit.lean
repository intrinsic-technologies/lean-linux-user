import LinuxUser.ProcessExit
import LinuxUser.Rseq
import LinuxUser.Syscalls.Futex
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Exit

def number : BitVec 64 := 60

def tidMask : BitVec 32 := 0x3fffffff

def waitersFlag : BitVec 32 := 0x80000000

def ownerDiedFlag : BitVec 32 := 0x40000000

def piTag : BitVec 64 := 1

def listLimit : Nat := 2048

private def handleDeath (caller : Tid) (address : BitVec 64) (pi pending : Bool) : SysM Bool := do
  if pi then throw (.gap "PI robust futex")
  if address.toNat % 4 != 0 then return false
  let some value ← readUser32 address | return false
  let owner := value &&& tidMask
  if pending && owner == 0 then
    Futex.wakeAt address
    return true
  if owner.toNat != caller.val then return true
  if !(← writeUser32 address ((value &&& waitersFlag) ||| ownerDiedFlag)) then return false
  if value &&& waitersFlag != 0 then Futex.wakeAt address
  return true

private def walk (caller : Tid) (head offset pending : BitVec 64) :
    Nat → BitVec 64 → SysM Bool
  | 0, _ => pure true
  | fuel + 1, tagged => do
    let entry := tagged &&& ~~~piTag
    if entry == head then return true
    let next ← readUser64 entry
    if entry != pending then
      if !(← handleDeath caller (entry + offset) (tagged &&& piTag != 0) false) then return false
    let some next := next | return false
    walk caller head offset pending fuel next

def robustCleanup (caller : Tid) (head : BitVec 64) : SysM Unit := do
  if head == 0 then return
  let some first ← readUser64 head | return
  let some offset ← readUser64 (head + 8) | return
  let some taggedPending ← readUser64 (head + 16) | return
  let pending := taggedPending &&& ~~~piTag
  if !(← walk caller head offset pending listLimit first) then return
  if pending != 0 then
    let _ ← handleDeath caller (pending + offset) (taggedPending &&& piTag != 0) true
  return

def clearChildTid (address : BitVec 64) : SysM Unit := do
  if address != 0 then
    let _ ← writeUser32 address 0
    Futex.wakeAt address
  return

def cleanup (tid : Tid) (task : Task) (shared : Bool) : SysM Unit := do
  robustCleanup tid task.robustHead
  if shared then clearChildTid task.clearChildTid

def mmShared (kernel : KernelData) (tid : Tid) (task : Task) : Bool :=
  kernel.tasks.toList.any fun (id, other) => id != tid && other.holdsResources && other.space == task.space

def beginThread (kernel : KernelData) (tid : Tid) (task : Task) (status : ExitStatus)
    (pfExiting : Bool := true) : KernelData := Id.run do
  if task.exitWork.isSome then return kernel
  let kernel := kernel.retargetSignals tid task (~~~task.blockedSignals)
  let store := match task.phase with | .starting _ addr => some addr | _ => none
  let work : Task.ExitWork := ⟨status, .cleanup, store, task.heldWait, pfExiting⟩
  let kernel := kernel.modifyTask tid fun t =>
    Rseq.clear { t with phase := .exiting work, pendingSignals := [] }
  if !kernel.onlyLiveThread tid task.process then return kernel
  return kernel.modifyProcess task.process fun group => { group with groupExit := group.groupExit <|> some status }

private def commitGroup (pid : ProcessId) (status : ExitStatus) : SysM (List (Tid × Task)) := do
  let kernel := (← get).kernel
  let some group := kernel.process? pid | throw (.invariant "an exiting thread group is missing")
  let members := kernel.threadsInOrder pid
  let status := group.groupExit.getD status
  let pendingExecs := kernel.pendingExecs.filter fun t _ => !(kernel.task? t).any (·.process == pid)
  let kernel := { kernel with pendingExecs }
  let kernel := kernel.modifyProcess pid fun p => { p with groupExit := some status }
  setKernel (members.foldl (fun k (id, task) => beginThread k id task status false) kernel)
  return members

private def passOverAncestors (kernel : KernelData) (intervening : List ProcessId) : SysM KernelData := do
  let mut kernel := kernel
  for ancestor in intervening do
    if (kernel.aliveThread? ancestor).isSome then
      match (kernel.process? ancestor).bind (·.childSubreaper.toOption) with
      | some true => throw (.input .invalid)
      | some false => pure ()
      | none =>
        kernel := kernel.modifyProcess ancestor fun p => { p with childSubreaper := .known false }
  return kernel

inductive SubreaperChoice where
  | subreaper
  | notSubreaper
  deriving DecidableEq

def SubreaperChoice.toAnswers : SubreaperChoice → List Answer
  | .subreaper => [.flag true]
  | .notSubreaper => [.flag false]

def SubreaperChoice.read : SysM SubreaperChoice := do
  let .flag set ← readAnswer | throw (.input .invalid)
  return if set then .subreaper else .notSubreaper

structure ReaperChoice (departing : Tid) where
  reaper : Nat
  valid : reaper ≠ 0 ∧ reaper < pidMaxLimit ∧ reaper ≠ departing.val
  deriving DecidableEq

def ReaperChoice.toAnswers {departing : Tid} (choice : ReaperChoice departing) : List Answer :=
  [.value choice.reaper]

def ReaperChoice.read (departing : Tid) : SysM (ReaperChoice departing) := do
  let .value reaper ← readAnswer | throw (.input .invalid)
  if valid : reaper ≠ 0 ∧ reaper < pidMaxLimit ∧ reaper ≠ departing.val then
    return ⟨reaper, valid⟩
  throw (.input .invalid)

private def initAdopter (kernel : KernelData) : SysM (KernelData × Tid) := do
  let reaper := kernel.namespaceReaper
  let some alive := kernel.aliveThread? .namespaceInit | return (kernel, reaper)
  if alive == reaper then return (kernel, reaper)
  let some init := kernel.process? .namespaceInit | return (kernel, reaper)
  match init.childSubreaper.toOption with
  | some true => return (kernel, alive)
  | some false => return (kernel, reaper)
  | none =>
    let subreaper := (← SubreaperChoice.read) == .subreaper
    let kernel := kernel.modifyProcess .namespaceInit fun p =>
      { p with childSubreaper := .known subreaper }
    return (kernel, if subreaper then alive else reaper)

private def adoptChildren (kernel : KernelData) (children : List ProcessId) (adopter : Tid) : SysM KernelData := do
  let mut kernel := kernel.reparentChildren children (some adopter)
  let zombies := children.filter fun pid => (kernel.process? pid).any (·.exitStatus.isSome)
  let first :: others := zombies | return kernel
  let (prepared, queue) ← liftM ((kernel.prepareParentNotification first).mapError Stop.gap)
  let mut remaining := others
  if queue then
    let allocated ← readSucceedsOr Errno.EAGAIN
    let pid ← if allocated then selectChild id first others else pure first
    kernel ← readWith (kernel.queueParentNotification pid allocated)
    remaining := zombies.erase pid
  else
    kernel := prepared
  for pid in remaining do
    let (prepared, _) ← liftM ((kernel.prepareParentNotification pid).mapError Stop.gap)
    kernel := prepared
  return kernel

private def checkInitExit (kernel : KernelData) (pid : ProcessId) : SysM Unit :=
  liftRequire (pid.requireNotGlobalInit kernel.hostFacts.nestedPidNamespace)

private def reparent (kernel : KernelData) (tid : Tid) (task : Task) : SysM KernelData := do
  let sibling := kernel.aliveThread? task.process
  let mut kernel := kernel
  if task.process == .namespaceInit && tid == kernel.namespaceReaper then
    if let some id := sibling then
      kernel := { kernel with namespaceReaper := id }
    else
      checkInitExit kernel task.process
      for (pid, child) in kernel.processes.toList do
        if pid != .namespaceInit then
          let owned := child.parentThread == some tid || kernel.parentProcess? child == some .namespaceInit
          unless child.exitStatus.isSome && owned do
            throw (.gap "PID namespace shutdown with remaining processes")
          kernel := kernel.reapProcess pid
      return kernel
  let children := kernel.childrenOf tid
  if children.isEmpty then return kernel
  if let some id := sibling then
    return kernel.reparentChildren children (some id)
  let modeledInit := (kernel.task? kernel.namespaceReaper).any (·.process == .namespaceInit)
  if modeledInit && task.process == .namespaceInit then
    return kernel.reparentChildren children (some kernel.namespaceReaper)
  let chain := kernel.ancestors task.process
  let beforeInit := chain.takeWhile (· != .namespaceInit)
  let rootedAtInit := modeledInit && chain.contains .namespaceInit
  let mayBeSubreaper (pid : ProcessId) : Bool :=
    (kernel.aliveThread? pid).isSome &&
      (kernel.process? pid).any (·.childSubreaper.toOption != some false)
  if rootedAtInit && !beforeInit.any mayBeSubreaper then
    let (updated, adopter) ← initAdopter kernel
    return ← adoptChildren updated children adopter
  if !kernel.tasks.toList.any (!·.2.pfExiting) then
    return kernel.reparentChildren children none
  let { reaper, .. } ← ReaperChoice.read tid
  if reaper == ProcessId.namespaceInit.val && modeledInit then
    let updated ← passOverAncestors kernel beforeInit
    let (updated, adopter) ← initAdopter updated
    return ← adoptChildren updated children adopter
  if (kernel.signalGroup? ⟨reaper⟩).isSome then
    let pid : ProcessId := ⟨reaper⟩
    let some group := kernel.process? pid | throw (.input .invalid)
    unless beforeInit.contains pid && group.childSubreaper.toOption != some false do
      throw (.input .invalid)
    let some adopter := kernel.aliveThread? pid | throw (.input .invalid)
    let updated ← passOverAncestors kernel (beforeInit.takeWhile (· != pid))
    let updated := if group.childSubreaper.toOption.isNone then
      updated.modifyProcess pid fun p => { p with childSubreaper := .known true }
    else updated
    return ← adoptChildren updated children adopter
  let boundary := match (kernel.process? (chain.getLastD task.process)).bind (·.externalParent) with
    | some (.pid parent) => parent == 0 || parent.toNat == ProcessId.namespaceInit.val
    | _ => false
  if rootedAtInit || (boundary && reaper != ProcessId.namespaceInit.val) then throw (.input .invalid)
  let updated ← passOverAncestors kernel beforeInit
  return updated.reparentChildren children none (.pid (BitVec.ofNat 32 reaper))

def advance (work : Task.ExitWork) (clear : Option Bool := none) : SysM Outcome := do
  let tid ← getCurrent
  let task ← getCurrentTask
  let kernel := (← get).kernel
  let status := work.status
  match work.stage with
  | .cleanup =>
    if let some address := work.childTidStore then
      let _ ← writeUser32 address (BitVec.ofNat 32 tid.val)
      modifyKernel fun k =>
        { k.modifyTask tid (fun t => { t with phase := .exiting { work with childTidStore := none } }) with current := none }
      return .exits
    if !work.pfExiting then
      let status := ((kernel.process? task.process).bind (·.groupExit)).getD status
      modifyKernel fun k =>
        { k.modifyTask tid (fun t => { t with phase := .exiting { work with status, pfExiting := true } }) with current := none }
      return .exits
    cleanup tid task (clear.getD (mmShared kernel tid task))
    modifyKernel fun k =>
      { k.modifyTask tid (fun t => { t with phase := .exiting { work with stage := .release } }) with current := none }
  | .release =>
    let kernel := kernel.modifyTask tid fun t => { t with phase := .exiting { work with stage := .notify } }
    setReleased (← liftM (({ kernel with current := none } : KernelData).releaseDeparted [task] |>.mapError Stop.gap))
  | .notify =>
    let pid := task.process
    let kernel := kernel.retireSignalTarget pid tid
    let kernel := if tid == pid.leaderTid then kernel.rememberLeader pid else kernel
    let kernel := { kernel with
      current := none, tasks := kernel.tasks.erase tid
      time.observations := kernel.time.observations.erase (.threadCpu tid) }
    let kernel ← reparent kernel tid task
    if kernel.tasks.toList.any (fun (_, t) => t.process == pid) then
      setKernel kernel
    else
      checkInitExit kernel pid
      let some group := kernel.process? pid
        | throw (.invariant "the departing task's process is missing")
      let waitStatus := group.groupExit.getD status
      let notifyStatus := if tid == pid.leaderTid then status else waitStatus
      let (kernel, events) ← liftM (kernel.finishProcess pid waitStatus notifyStatus |>.mapError Stop.gap)
      modify fun ctx => { ctx with kernel, events := ctx.events ++ events }
  return .exits

def runStages (tid : Tid) (stages : List Task.ExitStage := [.cleanup, .release, .notify])
    (clear : Option Bool := none) : SysM Unit := do
  let entering (work : Task.ExitWork) := work.childTidStore.isSome || !work.pfExiting
  for due in [entering, entering] ++ stages.map fun stage (work : Task.ExitWork) => work.stage == stage do
    let kernel := (← get).kernel
    if let some work := (kernel.task? tid).bind Task.exitWork then
      if due work then
        setKernel { kernel with current := some tid }
        let _ ← advance work clear

inductive YieldChoice where
  | yields
  | runs
  deriving DecidableEq

def YieldChoice.toAnswers : YieldChoice → List Answer
  | .yields => [.yield]
  | .runs => []

def YieldChoice.read : SysM YieldChoice := do
  if ← readIfNext .yield then return .yields
  return .runs

structure LastHolderChoice (externalUser : Bool) (holders : List Tid) where
  holder : Nat
  admitted : if holder = 0 then externalUser = true ∨ holders.length ≠ 1
    else externalUser = false ∧ holders.any (·.val == holder) = true
  deriving DecidableEq

def LastHolderChoice.toAnswers {externalUser : Bool} {holders : List Tid}
    (choice : LastHolderChoice externalUser holders) : List Answer :=
  [.value choice.holder]

def LastHolderChoice.read (externalUser : Bool) (holders : List Tid) :
    SysM (LastHolderChoice externalUser holders) := do
  let .value holder ← readAnswer | throw (.input .invalid)
  if admitted : if holder = 0 then externalUser = true ∨ holders.length ≠ 1
      else externalUser = false ∧ holders.any (·.val == holder) = true then
    return ⟨holder, admitted⟩
  throw (.input .invalid)

def execute (status : BitVec 32) : SysM Outcome := do
  let tid ← getCurrent
  let task ← getCurrentTask
  let kernel := (← get).kernel
  if kernel.onlyLiveThread tid task.process then checkInitExit kernel task.process
  modifyKernel fun k => { beginThread k tid task (.exited (status.setWidth 8).toNat) with current := none }
  if let .runs ← YieldChoice.read then runStages tid
  return .exits

def fatal (pid : ProcessId) (status : ExitStatus) : SysM Outcome := do
  checkInitExit (← get).kernel pid
  let members ← commitGroup pid status
  let kernel := (← get).kernel
  modifyKernel fun k => { k with current := none }
  if members.length == kernel.tasks.size && members.all (fun (_, t) =>
      t.robustHead == 0 && t.clearChildTid == 0 && !(t.phase matches .starting ..)) then
    for (tid, _) in members do runStages tid
  return .exits

def group (status : BitVec 32) : SysM Outcome := do
  let caller ← getCurrent
  let task ← getCurrentTask
  checkInitExit (← get).kernel task.process
  let members ← commitGroup task.process (.exited (status.setWidth 8).toNat)
  if members.any fun (_, t) => t.space != task.space then
    throw (.gap "a thread group whose threads hold different address spaces")
  if let .yields ← YieldChoice.read then
    modifyKernel fun k => { k with current := none }
    return .exits
  let kernel := (← get).kernel
  let externalUser := kernel.tasks.toList.any fun (_, t) =>
    t.process != task.process && t.holdsResources && t.space == task.space
  let holders := members.filter (·.2.holdsResources)
  let { holder, .. } ← LastHolderChoice.read externalUser (holders.map Prod.fst)
  runStages caller (clear := some (caller.val != holder))
  for (tid, _) in kernel.tasks.toList do
    if tid != caller && members.any (·.1 == tid) then
      runStages tid (clear := some (tid.val != holder))
  return .exits

end LinuxUser.Syscalls.Exit
