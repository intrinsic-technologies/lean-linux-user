import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.FileOperations
import LinuxUser.Syscalls.Time.Operations
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Epoll

open LinuxUser.Epoll

def createNumber : BitVec 64 := 213

def create1Number : BitVec 64 := 291

def ctlNumber : BitVec 64 := 233

def EPOLL_CTL_ADD : Nat := 1
def EPOLL_CTL_DEL : Nat := 2
def EPOLL_CTL_MOD : Nat := 3

def waitNumber : BitVec 64 := 232

def pwaitNumber : BitVec 64 := 281

def create (raw : RawArguments) : SysM (BitVec 64) := do
  if (raw.arg1.setWidth 32).toInt ≤ 0 then return Errno.EINVAL.result
  Files.createDescriptor (.epoll {}) Files.OpenFlags.O_RDWR

def create1 (raw : RawArguments) : SysM (BitVec 64) := do
  let flags := raw.arg1.setWidth 32
  if flags &&& ~~~Files.OpenFlags.O_CLOEXEC != 0 then return Errno.EINVAL.result
  Files.createDescriptor (.epoll {}) (Files.OpenFlags.O_RDWR ||| flags)

private def setState (id : OpenFileId) (state : State) : SysM Unit := do
  modify fun context => { context with kernel.openFiles.openFiles :=
    context.kernel.openFiles.openFiles.modify id fun file => { file with target := .epoll state } }

private def readEvent (pointer : BitVec 64) : SysM (Option LinuxUser.Epoll.Event) := do
  return (← readUserBytes pointer 12).map fun bytes =>
    ⟨BitVec.ofNat 32 (littleEndian (bytes.take 4)),
      BitVec.ofNat 64 (littleEndian (bytes.drop 4))⟩

private def fileReadiness (openFile : OpenFile) (events : BitVec 32) : SysM (BitVec 32) := do
  match Files.FileOperations.epollReadiness (← get).kernel openFile events with
  | .ok ready => return ready
  | .error reason => throw (.gap reason)

inductive AddChoice where
  | added
  | failed (error : Errno) (allowed : error = Errno.ENOMEM ∨ error = Errno.ENOSPC)
  deriving DecidableEq

def AddChoice.toAnswers : AddChoice → List Answer
  | .added => []
  | .failed error _ => [.error error]

def AddChoice.read : SysM AddChoice := do
  match ← readLeadingError? (strict := true)
      fun error => error = Errno.ENOMEM ∨ error = Errno.ENOSPC with
  | some ⟨error, allowed⟩ => return .failed error allowed
  | none => return .added

def ctl (raw : RawArguments) : SysM (BitVec 64) := do
  let operation := (raw.arg2.setWidth 32).toNat
  let event ← if operation == EPOLL_CTL_DEL then pure (some ⟨0, 0⟩) else readEvent raw.arg4
  let some event := event | return Errno.EFAULT.result
  let some (epid, epfile) ← Files.openDescription? (raw.arg1.setWidth 32) | return Errno.EBADF.result
  let some (id, file) ← Files.openDescription? (raw.arg3.setWidth 32) | return Errno.EBADF.result
  let kernel := (← get).kernel
  if let some error ← Files.FileOperations.epollAdmission kernel file.target then
    return error.result
  if epid == id then return Errno.EINVAL.result
  let state ← match epfile.target.testEpoll with
    | .is state => pure state
    | .isNot => return Errno.EINVAL.result
    | .unknown => throw (.gap "epoll_ctl on a descriptor outside the model")
  if event.events &&& EPOLLEXCLUSIVE != 0 then
    let nested ← match file.target.testEpoll with
      | .is _ => pure true
      | .isNot => pure false
      | .unknown => throw (.gap "epoll_ctl on a target outside the model")
    if operation == EPOLL_CTL_MOD ||
        operation == EPOLL_CTL_ADD && (nested || event.events &&& ~~~exclusiveOkBits != 0) then
      return Errno.EINVAL.result
  if state.scan.isSome then throw (.gap "epoll_ctl during a delivery scan on its instance")
  if event.events &&& (EPOLLEXCLUSIVE ||| EPOLLWAKEUP) != 0 then
    throw (.gap "epoll exclusive or wakeup interest")
  let key := { file := id, descriptor := (raw.arg3.setWidth 32).toNat : Key }
  if operation == EPOLL_CTL_ADD then
    if (state.find? key).isSome then return Errno.EEXIST.result
    if let .failed error _ ← AddChoice.read then return error.result
    setState epid (state.set key event (← fileReadiness file event.events))
  else if operation == EPOLL_CTL_DEL then
    if (state.find? key).isNone then return Errno.ENOENT.result
    setState epid (state.remove (· == key))
  else if operation == EPOLL_CTL_MOD then
    if (state.find? key).isNone then return Errno.ENOENT.result
    setState epid (state.set key event (← fileReadiness file event.events))
  else return Errno.EINVAL.result
  return 0

private def stateFor (id : OpenFileId) : SysM State := do
  let some file := (← get).kernel.openFiles.openFiles.get? id
    | throw (.gap "epoll wait references an absent open description")
  match file.target.testEpoll with
  | .is state => return state
  | .isNot | .unknown => throw (.gap "epoll wait references another target")

private def readiness (id : OpenFileId) (events : BitVec 32) : SysM (BitVec 32) := do
  let some file := (← get).kernel.openFiles.openFiles.get? id
    | throw (.gap "epoll interest in a released open description")
  fileReadiness file events

private def scanStep (pending : LinuxUser.Epoll.Wait) (progress : Progress) : SysM Outcome := do
  let id := pending.file
  let state ← stateFor id
  let some scan := state.scan | throw (.gap "epoll waiter's scan is absent")
  if let some (key, event) := progress.ready then
    let address := pending.buffer + BitVec.ofNat 64 (12 * progress.count)
    let copied ← if ← writeUser32 address event.events then
      writeUser64 (address + 4) event.data else pure false
    if !copied then
      let scan := if (state.find? key).isSome then
        { scan with candidates := key :: scan.candidates } else scan
      setState id { state with scan := some scan }
      let progress := { progress with faulted := true, ready := none }
      return ← block (.epoll { pending with scan := some progress })
    if let some interest := state.find? key then setState id (state.delivered interest)
    let progress := { progress with count := progress.count + 1, ready := none }
    return ← block (.epoll { pending with scan := some progress })
  let next := if progress.faulted || progress.count == pending.maxevents then none
    else scan.candidates.head?
  let some key := next
    | setState id state.finishScan
      if progress.count != 0 then return .returns (BitVec.ofNat 64 progress.count)
      if progress.faulted then return .returns Errno.EFAULT.result
      if progress.timedOut then return .returns 0
      if (← getCurrentTask).signalPending then return .returns Errno.EINTR.result
      block (.epoll { pending with scan := none })
  setState id { state with scan := some { scan with candidates := scan.candidates.drop 1 } }
  let some interest := state.find? key | block (.epoll pending)
  let events := interest.matches (← readiness key.file interest.event.events)
  if events == 0 then return ← block (.epoll pending)
  let progress := { progress with ready := some (key, { interest.event with events }) }
  block (.epoll { pending with scan := some progress })

def wait (raw : RawArguments) : SysM Outcome := do
  let some (id, file) ← Files.openDescription? (raw.arg1.setWidth 32) | return .returns Errno.EBADF.result
  let maxevents := raw.arg3.setWidth 32
  if maxevents.toInt ≤ 0 || maxevents.toNat > 2147483647 / 12 then
    return .returns Errno.EINVAL.result
  if !AddressSpace.isUserRange raw.arg2.toNat (12 * maxevents.toNat) then
    return .returns Errno.EFAULT.result
  let state ← match file.target.testEpoll with
    | .is state => pure state
    | .isNot => return .returns Errno.EINVAL.result
    | .unknown => throw (.gap "epoll_wait on a descriptor outside the model")
  if state.scan.isSome then throw (.gap "epoll_wait during another task's delivery scan")
  let timeout := raw.arg4.setWidth 32
  let deadline ← if timeout.toInt > 0 then some <$> Time.deadlineAfter timeout.toNat
    else pure none
  let pending : LinuxUser.Epoll.Wait :=
    { file := id, buffer := raw.arg2, maxevents := maxevents.toNat, deadline }
  if state.pending.isEmpty then
    if timeout == 0 then return .returns 0
    return ← block (.epoll pending)
  setState id state.startScan
  block (.epoll { pending with scan := some { timedOut := timeout == 0 } })

def pwait (raw : RawArguments) : SysM Outcome := do
  if raw.arg5 != 0 then throw (.gap "epoll_pwait with a signal mask")
  wait raw

inductive ResumeChoice where
  | timedOut
  | woken
  deriving DecidableEq

def ResumeChoice.toAnswers : ResumeChoice → List Answer
  | .timedOut => [.flag true]
  | .woken => [.flag false]

def ResumeChoice.read : SysM ResumeChoice := do
  let .flag expired ← readAnswer | throw (.input .invalid)
  return if expired then .timedOut else .woken

inductive ScanChoice where
  | scans
  | skips
  deriving DecidableEq

def ScanChoice.toAnswers : ScanChoice → List Answer
  | .scans => [.flag true]
  | .skips => [.flag false]

def ScanChoice.read : SysM ScanChoice := do
  let .flag woken ← readAnswer | throw (.input .invalid)
  return if woken then .scans else .skips

def resume (pending : LinuxUser.Epoll.Wait) : SysM Outcome := do
  if let some progress := pending.scan then return ← scanStep pending progress
  let expired := (← ResumeChoice.read) == .timedOut
  if expired then
    Time.readExpiry pending.deadline
    let others := (← get).kernel.tasks.toList.any fun (_, task) => match task.phase with
      | .blocked _ (.epoll other) => other.file == pending.file
      | _ => false
    if others then
      if let .skips ← ScanChoice.read then return .returns 0
  let state ← stateFor pending.file
  if state.scan.isSome then return ← block (.epoll pending)
  if state.pending.isEmpty then
    if expired then return .returns 0
    if (← getCurrentTask).signalPending then throw (.input .invalid)
    return ← block (.epoll pending)
  setState pending.file state.startScan
  block (.epoll { pending with scan := some { timedOut := expired } })

def interrupt (pending : LinuxUser.Epoll.Wait) : SysM Outcome := do
  let state ← stateFor pending.file
  if pending.scan.isSome || state.scan.isSome || !state.pending.isEmpty then
    throw (.input .invalid)
  return .returns Errno.EINTR.result

end LinuxUser.Syscalls.Epoll
