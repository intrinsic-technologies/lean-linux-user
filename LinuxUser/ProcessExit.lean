import LinuxUser.Syscalls.Monad
import LinuxUser.OpenFileRelease
import LinuxUser.Signal.Pending
import LinuxUser.Driver.Memory
import LinuxUser.Driver.Process

namespace LinuxUser

private def KernelData.retainBacking (s : KernelData) : KernelData :=
  let files : Std.TreeSet Nat := .ofList s.fileSystem.pages
  let mapped := s.spaces.foldl (fun ids _ space => space.pages.foldl (fun held _ page =>
    page.backing.elim held (fun id => held.insert id)) ids) files
  let held := s.withDriverPages mapped
  { s with backing.pages := s.backing.pages.filter fun id _ =>
    !s.backing.allocated id || held.contains id || s.driverHoldsPage id }

def KernelData.releaseDeparted (s : KernelData) (departed : List Task) : Except String KernelData := do
  let live := s.tasks.toList.filter (·.2.holdsResources)
  if live.isEmpty then return s
  let mut kernel := s
  for task in departed do
    let mut tableFiles : List OpenFileId := []
    if !live.any (fun (_, t) => t.fileTable == task.fileTable) then
      if let some table := kernel.fileTable? task.fileTable then
        tableFiles := table.descriptors.foldl (fun refs _ fd => fd.openFileId :: refs) []
      kernel := { kernel with fileTables := kernel.fileTables.erase task.fileTable }
    if !live.any (fun (_, t) => t.space == task.space) then
      kernel := { kernel with spaces := kernel.spaces.erase task.space }
    if !live.any (fun (_, t) => t.fsContext == task.fsContext) then
      kernel := { kernel with fsContexts := kernel.fsContexts.erase task.fsContext }
    let waitFiles := match task.heldWait with
      | some (.driver wait) => s.driverWaitHolds wait
      | some wait => wait.releaseOrder kernel.openFileHeld
      | _ => []
    for file in tableFiles ++ waitFiles do
      kernel ← kernel.releaseOpenFileChecked file
  let removedSpace := kernel.spaces.size != s.spaces.size
  if removedSpace then
    for (file, _) in s.openFiles.openFiles.toList do
      if s.openFileHeldByDriverMapping file then kernel := kernel.releaseOpenFile file
  if s.driverLeavesUnspecified (.exit kernel) then
    throw "KVM destruction during process exit"
  kernel := { kernel with time.observations := kernel.time.observations.filter fun clock _ =>
    match clock with
    | .threadCpu tid => kernel.tasks.contains tid
    | _ => true }
  return if removedSpace then kernel.retainBacking else kernel

def KernelData.reapProcess (s : KernelData) (pid : ProcessId) : KernelData :=
  { s with processes := s.processes.erase pid, time.observations := s.time.observations.erase (.processCpu pid)
           tasks := s.tasks.map fun _ t =>
    match t.phase with
    | .blocked entry (.child (.pid wanted) address usage) =>
      if wanted == pid.leaderTid then
        { t with phase := .blocked entry (.child .stalePid address usage) }
      else t
    | _ => t }

def KernelData.reapExternal (s : KernelData) (pid : ProcessId) : Option KernelData := do
  let group ← s.process? pid
  guard (group.parentThread.isNone && group.exitStatus.isSome)
  return s.reapProcess pid

def KernelData.rememberLeader (s : KernelData) (pid : ProcessId) : KernelData := Id.run do
  let some leader := s.task? pid.leaderTid | return s
  return s.modifyProcess pid fun p => { p with exitedLeader := some ⟨leader.credentials, leader.blockedSignals⟩ }

def KernelData.prepareParentNotification (s : KernelData) (pid : ProcessId) :
    Except String (KernelData × Bool) := do
  let some child := s.process? pid | throw "missing child for exit notification"
  let some owner := child.parentThread | do
    if child.externalParent.isNone && s.tasks.isEmpty then
      return ({ s with processes := s.processes.erase pid }, false)
    return (s, false)
  let some recipient := s.task? owner | throw "missing parent thread of an exiting process"
  let some parent := s.process? recipient.process | throw "missing parent of an exiting process"
  let action := parent.action Signal.SIGCHLD
  unless action.handler == Signal.SIG_IGN || parent.groupExit.isSome ||
      parent.sharedPending.any (·.number == Signal.SIGCHLD) do
    if !action.ignores Signal.SIGCHLD || Signal.member recipient.blockedSignals Signal.SIGCHLD then
      return (s, true)
  let autoReap := action.handler == Signal.SIG_IGN || action.flags &&& Signal.SA_NOCLDWAIT != 0
  return (if autoReap then s.reapProcess pid else s, false)

def KernelData.finishProcess (s : KernelData) (pid : ProcessId) (status notifyStatus : ExitStatus) :
    Except String (KernelData × List Event) := do
  let s := s.modifyProcess pid fun p => { p with groupExit := some status, leaderExitStatus := some notifyStatus }
  let (s, queue) ← s.prepareParentNotification pid
  if queue then return ({ s with notifyingChild := some pid }, [])
  return (s, [.exit pid status])

def KernelData.queueParentNotification (s : KernelData) (pid : ProcessId) (allocated : Bool)
    (answers : List Syscalls.Answer) :
    Option (KernelData × List Syscalls.Answer) := do
  let child ← s.process? pid
  let notifyStatus ← child.leaderExitStatus
  let suggested ← child.parentThread
  let parentId := (← s.task? suggested).process
  let parent ← s.process? parentId
  let leader ← child.exitedLeader
  let (info, dumped, remaining) ← match allocated, answers with
    | false, tail => some (Signal.Info.unqueued Signal.SIGCHLD, child.coreDumped, tail)
    | true, .value userTicks :: .value systemTicks :: tail => do
      let maxTicks := (2^64 - 1) / (nanosecondsPerSecond / userHz)
      guard (userTicks ≤ maxTicks && systemTicks ≤ maxTicks)
      let (code, value, dumped, remaining) ← match notifyStatus, tail with
        | .exited n, _ => some (Signal.CLD_EXITED, n, none, tail)
        | .killed n false, _ => some (Signal.CLD_KILLED, n, none, tail)
        | .killed n true, _ => do
          let (dumped, rest) ← match child.coreDumped, tail with
            | some dumped, _ => some (dumped, tail)
            | none, .flag dumped :: rest => some (dumped, rest)
            | _, _ => none
          some (if dumped then Signal.CLD_DUMPED else Signal.CLD_KILLED, n, some dumped, rest)
      let info := Signal.Info.sent Signal.SIGCHLD pid.val leader.credentials.uid.toNat code
      some ({ info with childStatus := BitVec.ofNat 32 value
                        userTicks := BitVec.ofNat 64 userTicks
                        systemTicks := BitVec.ofNat 64 systemTicks }, dumped, remaining)
    | _, _ => none
  let kernel := (s.wakeForSignal parentId suggested Signal.SIGCHLD).1
  let kernel := kernel.modifyProcess parentId fun p => { p with sharedPending := p.sharedPending ++ [info] }
  let kernel := kernel.modifyProcess pid fun p => { p with coreDumped := dumped }
  let autoReap := (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0
  return (if autoReap then kernel.reapProcess pid else kernel, remaining)

def KernelData.notifyParent (s : KernelData) (answers : List Syscalls.Answer) :
    Option (KernelData × List Event) := do
  let pid ← s.notifyingChild
  let status ← (s.process? pid).bind Process.exitStatus
  let answer :: tail := answers | none
  let allocated ← answer.succeedsOr? Syscalls.Errno.EAGAIN
  let (kernel, []) ← s.queueParentNotification pid allocated tail | none
  return ({ kernel with notifyingChild := none }, [.exit pid status])

def Syscalls.selectChild {α : Type} (pidOf : α → ProcessId) (first : α) (others : List α) : SysM α := do
  if others.isEmpty then return first
  let .value id ← readAnswer | throw (.input .invalid)
  let some child := (first :: others).find? (fun child => (pidOf child).val == id) | throw (.input .invalid)
  return child

end LinuxUser
