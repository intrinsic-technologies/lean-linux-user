import LinuxUser.Memory.StackGrowth
import LinuxUser.Syscalls.Answer
import LinuxUser.Syscalls.Result
import LinuxUser.Memory.UserCopy

namespace LinuxUser.Syscalls

structure RawArguments where
  arg1 : BitVec 64
  arg2 : BitVec 64
  arg3 : BitVec 64
  arg4 : BitVec 64
  arg5 : BitVec 64
  arg6 : BitVec 64

structure CpuInfo where
  vendor : Recorded (BitVec 32 × BitVec 32 × BitVec 32) := .unknown
  deriving Inhabited

structure Context where
  kernel : KernelData
  answers : List Answer
  events : List Event := []
  failedGrowths : Option (List (AddressSpaceId × Nat)) := none
  cpu : CpuInfo := {}

abbrev SysM := StateT Context (Except Stop)

abbrev Handler := RawArguments → SysM Outcome

def Handler.returning (body : RawArguments → SysM (BitVec 64)) : Handler :=
  fun arguments => Outcome.returns <$> body arguments

end LinuxUser.Syscalls

namespace LinuxUser.MissingFact

open Syscalls (Stop)

def stop : MissingFact → Stop
  | .prlimit64NofileCeiling | .openNofile | .getrlimitLimitPair => .unsupported
  | fact => .gap fact.reason

end LinuxUser.MissingFact

namespace LinuxUser.Syscalls

def liftRequire {α : Type} : Except MissingFact α → SysM α
  | .ok value => pure value
  | .error fact => throw fact.stop

end LinuxUser.Syscalls

namespace LinuxUser.Recorded

open Syscalls (SysM liftRequire)

variable {α : Type}

def require (recorded : Recorded α) (fact : MissingFact) : SysM α :=
  liftRequire (recorded.requireExcept fact)

def requireThat (recorded : Recorded α) (covered : α → Bool) (fact : MissingFact) : SysM α :=
  liftRequire (recorded.requireThatExcept covered fact)

def requireHolds (recorded : Recorded Bool) (fact : MissingFact) : SysM Unit :=
  liftRequire (recorded.requireHoldsExcept fact)

end LinuxUser.Recorded

namespace LinuxUser.Syscalls

def readAnswer : SysM Answer := do
  let context ← get
  match context.answers with
  | [] => throw (.input .missing)
  | answer :: rest =>
    set { context with answers := rest }
    return answer

def readSucceedsOr (error : Errno) : SysM Bool := do
  let some success := (← readAnswer).succeedsOr? error | throw (.input .invalid)
  return success

def readErrorAnswer? (errors : List Errno) : SysM (Option Errno) := do
  match ← readAnswer with
  | .value 0 => return none
  | .error error =>
    if errors.contains error then return some error
    throw (.input .invalid)
  | _ => throw (.input .invalid)

def readCount : SysM Nat := do
  let .value count ← readAnswer | throw (.input .invalid)
  return count

def peekAnswer? : SysM (Option Answer) :=
  return (← get).answers.head?

def peekError? : SysM (Option Errno) := do
  let some (.error error) ← peekAnswer? | return none
  return some error

def peekAnswers (count : Nat) : SysM (List Answer) :=
  return (← get).answers.take count

def noAnswerLeft : SysM Bool :=
  return (← get).answers.isEmpty

def readErrorAnswerOrGap? (errors uncovered : List Errno) (gap : String) : SysM (Option Errno) := do
  match ← readAnswer with
  | .value 0 => return none
  | .error error =>
    if errors.contains error then return some error
    if !uncovered.contains error then throw (.input .invalid)
    if !(← noAnswerLeft) then throw (.input .extra)
    throw (.environment gap)
  | _ => throw (.input .invalid)

def oneAnswerLeft : SysM Bool :=
  return (← get).answers matches [_]

def answerAhead (answer : Answer) : SysM Bool :=
  return (← get).answers.contains answer

def readIfNext (answer : Answer) : SysM Bool := do
  if (← peekAnswer?) != some answer then return false
  discard readAnswer
  return true

def readAnswers (count : Nat) : SysM (List Answer) := do
  let context ← get
  let items := context.answers.take count
  if items.length != count then throw (.input .missing)
  set { context with answers := context.answers.drop count }
  return items

def readWith {α : Type} (reader : List Answer → Option (α × List Answer)) : SysM α := do
  let some (value, rest) := reader (← get).answers | throw (.input .invalid)
  modify fun context => { context with answers := rest }
  return value

def readLeadingError? (takes : Errno → Prop) [DecidablePred takes] (strict : Bool := false) :
    SysM (Option { error : Errno // takes error }) := do
  let some error ← peekError? | return none
  if taken : takes error then
    discard readAnswer
    return some ⟨error, taken⟩
  if strict then throw (.input .invalid)
  return none

def setKernel (kernel : KernelData) : SysM Unit :=
  modify fun context => { context with kernel }

def modifyKernel (f : KernelData → KernelData) : SysM Unit := do
  setKernel (f (← get).kernel)

def setTime (time : TimeState) : SysM Unit :=
  modifyKernel fun kernel => { kernel with time }

def Stop.copyFaultWithinWritablePrefix : Stop :=
  .invariant "a copy within the caller's writable buffer prefix faults"

def Stop.heldOpenFileMissing : Stop :=
  .invariant "the open description a blocked call waits on is missing"

def getCurrent : SysM Tid := do
  match (← get).kernel.current with
  | some tid => return tid
  | none => throw (.invariant "no task is current")

def getCurrentTask : SysM Task := do
  let some value := (← get).kernel.currentTask? | throw (.invariant "the current task is missing")
  return value

def modifyCurrentTask (f : Task → Task) : SysM Unit := do
  let tid ← getCurrent
  let task ← getCurrentTask
  modifyKernel fun kernel => kernel.setTask tid (f task)

def getAddressSpace : SysM AddressSpace := do
  let some value := (← get).kernel.currentSpace?
    | throw .currentSpaceMissing
  return value

def getProcess : SysM Process := do
  let some value := (← get).kernel.currentProcess?
    | throw (.invariant "the current task's process is missing")
  return value

def getFileTable : SysM FileTable := do
  let some value := (← get).kernel.currentFileTable?
    | throw (.invariant "the current task's descriptor table is missing")
  return value

def getFsContext : SysM FsContext := do
  let some value := (← get).kernel.currentFsContext?
    | throw (.invariant "the current task's filesystem context is missing")
  return value

def getSyscallEntry : SysM SyscallEntry := do
  let .syscall entry := (← getCurrentTask).phase
    | throw (.invariant "the current task has no pending syscall entry")
  return entry

def getEntryContext : SysM Machine.ThreadContext :=
  return (← getSyscallEntry).context

def modifyEntryContext (f : Machine.ThreadContext → Except Stop Machine.ThreadContext) : SysM Unit := do
  let context ← liftM (f (← getEntryContext))
  modifyCurrentTask fun task => { task with phase := .syscall ⟨context⟩ }

private def checkStackGrowthFor (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    SysM Unit := do
  let context ← get
  let kernel := context.kernel
  let some space := kernel.space? task.space | return
  if space.accessiblePrefix kernel.backing access address length == length then return
  let .grows start count _ _ := StackGrowth.accessOutcome kernel task.space
      ((kernel.limits? task).getD {}) access address length
    | return
  let some failed := context.failedGrowths | throw (.gap StackGrowth.copyGapReason)
  let stack := (task.space, start + count)
  if failed.contains stack then return
  if ← readSucceedsOr Errno.EFAULT then
    throw (.input (.grewStack task.space.val start count (← get).answers.length))
  modify fun context => { context with failedGrowths := some (stack :: failed) }

def checkUserAccessFor (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    SysM Unit := do
  if ((← get).kernel.pastEndStop? task.space access address length).isSome then
    throw (.gap KernelData.pastEndGapReason)
  checkStackGrowthFor task access address length

def checkUserAccess (access : AddressSpace.Access) (address length : Nat) : SysM Unit := do
  let some task := (← get).kernel.currentTask? | return
  checkUserAccessFor task access address length

def checkUserString (address length : Nat) : SysM Unit := do
  let kernel := (← get).kernel
  let some task := kernel.currentTask? | return
  let some space := kernel.space? task.space | return
  let readable := (space.readPrefix kernel.backing .read address length).bytes
  match readable.idxOf? 0 with
  | none => checkUserAccessFor task .read address (min length (readable.length + 1))
  | some nul =>
    let word := 8 * (nul / 8 + 1)
    if word ≤ length then checkStackGrowthFor task .read address word

def block (wait : Wait) : SysM Outcome := do
  let entry ← getSyscallEntry
  modifyCurrentTask fun task => { task with phase := .blocked entry wait }
  return .blocked

def failStore (address : BitVec 64) (count : Nat) : SysM Unit :=
  modifyKernel (·.failedStore address.toNat count)

def putUser (address value : BitVec 64) : SysM Bool := do
  checkUserAccess .write address.toNat 8
  let bytes := (List.range 8).map fun index => UInt8.ofNat (value.toNat / 2 ^ (8 * index))
  let some kernel := (← get).kernel.copyToUser address.toNat bytes
    | do failStore address 8; return false
  setKernel kernel
  return true

private def releaseOutput? (socket : Socket) : Option Socket.NetworkOutput :=
  match socket.protocolState with
  | .vsock (.connected ..) => some .vsockClose
  | .vsock .unconnected | .vsock (.connecting _) | .vsock (.failed ..) => none

def setReleased (kernel : KernelData) : SysM Unit := do
  let outputs := (← get).kernel.sockets.sockets.toList.filterMap fun (id, socket) =>
    if kernel.sockets.sockets.contains id then none
    else (releaseOutput? socket).map (Event.socketOutput id)
  modify fun context => { context with kernel, events := context.events ++ outputs }

def applyRelease (effect : Effect) : SysM (BitVec 64) := do
  setReleased effect.kernel
  return effect.value

def applyEffect (effect : Effect) : SysM (BitVec 64) := do
  setKernel effect.kernel
  return effect.value

private def growingStacksFrom {α : Type} (body : SysM α) (context : Context) :
    Nat → KernelData → List Answer → Except Stop (α × Context)
  | 0, _, _ =>
    throw (.invariant "a call ran again for more stack growths than its reply has answers")
  | fuel + 1, kernel, answers =>
    match body.run { context with kernel, answers, failedGrowths := some [] } with
    | .error (.input (.grewStack space start count remaining)) =>
      let id : AddressSpaceId := ⟨space⟩
      match kernel.mappingAt? id ((start + count) * BackingStore.pageSize) with
      | some stack =>
        growingStacksFrom body context fuel
          (StackGrowth.grow kernel id start count stack.permissions stack.kind)
          (answers.eraseIdx (answers.length - remaining - 1))
      | none => throw (.gap "a stack growth under a copy that the call's own effects moved")
    | .ok (value, after) => .ok (value, { after with failedGrowths := context.failedGrowths })
    | .error stop => .error stop

def growingStacks {α : Type} (body : SysM α) : SysM α := fun context =>
  growingStacksFrom body context (context.answers.length + 1) context.kernel context.answers

def runOutcome (kernel : KernelData) (answers : List Answer)
    (body : SysM Outcome) (cpu : CpuInfo := {}) : Except Stop Result := do
  let (outcome, context) ← body.run { kernel, answers, cpu }
  if !context.answers.isEmpty then throw (.input .extra)
  return { outcome, kernel := context.kernel, events := context.events }

def run (kernel : KernelData) (answers : List Answer)
    (body : SysM (BitVec 64)) (cpu : CpuInfo := {}) : Except Stop Result :=
  runOutcome kernel answers (Outcome.returns <$> body) cpu

end LinuxUser.Syscalls
