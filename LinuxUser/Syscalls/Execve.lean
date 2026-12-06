import LinuxUser.Loader
import LinuxUser.Memory.FileMapping
import LinuxUser.Rseq
import LinuxUser.Syscalls.Exit
import LinuxUser.Syscalls.Files.StatResult
import LinuxUser.Driver.Process
import LinuxUser.Syscalls.Files.Open

namespace LinuxUser.Syscalls.Execve

def number : BitVec 64 := 59

abbrev Choice := Loader.Choice

def Choice.toAnswers (choice : Choice) : List Answer :=
  [.value choice.stackTop, .value choice.stackAlign, .flag choice.randomizeBrk,
    .value choice.brkOffset, .bytes choice.random, .value choice.loadBias] ++
    (choice.interpreterBias.map Answer.value).toList

abbrev answers (choice : Choice) : List Answer := choice.toAnswers

def Choice.read (executable : Loader.Executable) : SysM Choice := do
  let .value stackTop ← readAnswer | throw (.input .invalid)
  let .value stackAlign ← readAnswer | throw (.input .invalid)
  let .flag randomizeBrk ← readAnswer | throw (.input .invalid)
  let .value brkOffset ← readAnswer | throw (.input .invalid)
  let .bytes random ← readAnswer | throw (.input .invalid)
  let .value loadBias ← readAnswer | throw (.input .invalid)
  let interpreterBias ← if executable.interpreterHeader.isNone then pure none else do
    let .value offset ← readAnswer | throw (.input .invalid)
    pure (some offset)
  let choice : Loader.Choice := { stackTop, stackAlign, randomizeBrk, brkOffset, random, loadBias, interpreterBias }
  unless choice.Possible executable do throw (.input .invalid)
  return choice

private abbrev CopyM := ExceptT Errno SysM

private def pointers (address : Nat) : CopyM (List Nat) := do
  if address == 0 then return []
  loop (Loader.maxArgStrings + 1) address []
where
  loop : Nat → Nat → List Nat → CopyM (List Nat)
    | 0, _, _ => throw Errno.E2BIG
    | fuel + 1, address, reversed => do
      liftM (checkUserAccess .read address 8)
      let space ← liftM getAddressSpace
      let backing := (← liftM (get : SysM Context)).kernel.backing
      unless AddressSpace.isUserRange address 8 do throw Errno.EFAULT
      let some bytes := space.readBytes backing address 8 | throw Errno.EFAULT
      let pointer := littleEndian bytes
      if pointer == 0 then return reversed
      if pointer ≥ 2 ^ 64 - Errno.MAX_ERRNO then throw Errno.EFAULT
      loop fuel (address + 8) (pointer :: reversed)

private def growthGap : CopyM Unit :=
  liftM (throw (.gap "RLIMIT_AS or vm.overcommit_memory could refuse the argument copy") : SysM Unit)

private def strings (pointers : List Nat) (budget : Nat) (used : Nat) (mayFail : Nat → Bool) :
    CopyM (List (List UInt8) × Nat × Nat) := do
  let mut copied := []
  let mut remaining := budget
  let mut used := used
  for address in pointers do
    let space ← liftM getAddressSpace
    let backing := (← liftM (get : SysM Context)).kernel.backing
    let result := Files.copyString space backing address Loader.maxArgStrlen
    let length := match result with
      | .copied bytes => min Loader.maxArgStrlen ((bytes.length / 8 + 1) * 8)
      | .error _ => Loader.maxArgStrlen
    liftM (checkUserString address length)
    match result with
    | .error .nameTooLong => throw Errno.E2BIG
    | .error error => throw error.toErrno
    | .copied bytes =>
      if remaining < bytes.length + 1 then throw Errno.E2BIG
      remaining := remaining - (bytes.length + 1)
      used := used + bytes.length + 1
      if mayFail used then growthGap
      copied := bytes :: copied
  return (copied, remaining, used)

private def input (path : List UInt8) (argv envp : Nat) (stackLimit : Nat) (mayFail : Nat → Bool) :
    CopyM Loader.Input := do
  let arguments ← pointers argv
  let environment ← pointers envp
  let limit := Loader.argumentLimit stackLimit
  let reserved := Loader.argumentPointerBytes arguments.length environment.length
  if limit ≤ reserved then throw Errno.E2BIG
  let budget := min (limit - reserved) (max (stackLimit / Loader.pageSize * Loader.pageSize)
    Loader.pageSize - 8)
  if budget < path.length + 1 then throw Errno.E2BIG
  if mayFail (path.length + 1) then growthGap
  if ← readIfNext (.error .E2BIG) then throw Errno.E2BIG
  let (environment, remaining, used) ← strings environment (budget - (path.length + 1))
    (path.length + 1) mayFail
  let (arguments, remaining, _) ← strings arguments remaining used mayFail
  if arguments.isEmpty && remaining == 0 then throw Errno.E2BIG
  return { argv := arguments, envp := environment, execfn := path }

private def readLeadingErrno? (errors : Errno → Bool) : SysM (Option Errno) := do
  return (← readLeadingError? (errors · = true)).map (·.val)

private def allocationErrors : List Errno :=
  [Files.Open.OpenFileAllocationError.systemWideLimit, .outOfMemory].map (·.toErrno)

private def readInterpreterOpenFailure? : SysM (Option Errno) := do
  let .flag true :: .error error :: _ ← peekAnswers 2 | return none
  discard (readAnswers 2)
  return some error

private def programHeaderReadError : Errno := Errno.ELIBBAD

private def refuseBefore {α : Type} (failure : Loader.Failure) (pending : Option Errno) :
    ExceptT Loader.Failure SysM α := do
  if pending.isSome then liftM (throw (.input .invalid) : SysM Unit)
  throw failure

private def openExecutable (path : List UInt8) (interpreter : Option (Option Errno)) :
    ExceptT Loader.Failure SysM Files.StatResult.FoundFile := do
  let chosen := interpreter.join
  let allocation ← if interpreter.isSome then pure (chosen.filter allocationErrors.contains)
    else liftM (readLeadingErrno? allocationErrors.contains)
  if let some error := allocation then throw (.refused error.val "exec open-file allocation failed")
  if interpreter.isSome && path.isEmpty then return ← refuseBefore Loader.emptyPathExecFailure chosen
  let kernel := (← liftM (get : SysM Context)).kernel
  let caller ← liftM getCurrentTask
  let cwd ← liftM getFsContext
  let lookup := Files.StatResult.lookup kernel cwd caller.credentials path .follow
  let found ← if interpreter.isSome then
      let storage := chosen.filter fun error => (Files.LookupStorageError.ofErrno? error).isSome
      match lookup, storage with
      | .gap reason, _ => liftM (throw (.gap reason) : SysM Files.StatResult.FoundFile)
      | _, some error => throw (.refused error.val "exec path lookup failed")
      | .failed error, none => refuseBefore (.refused error.val "exec path lookup failed") chosen
      | .found found, none => pure found
    else ExceptT.mk do
      return (← lookup.reply).mapError fun error => .refused error.val "exec path lookup failed"
  let implementation ← match Loader.checkExecAccess kernel.fileSystem caller.credentials found.file
      found.metadata with
    | .ok implementation => pure implementation
    | .error (.refused error reason) => refuseBefore (.refused error reason) chosen
    | .error failure => throw failure
  let callback ← if interpreter.isSome then pure (chosen.filter implementation.openCallbackErrors.contains)
    else liftM (readLeadingErrno? implementation.openCallbackErrors.contains)
  if let some error := callback then throw (.refused error.val "exec open callback failed")
  let pending := chosen.filter (· != programHeaderReadError)
  if pending.isSome then liftM (throw (.input .invalid) : SysM Unit)
  let writers := kernel.openFiles.openFiles.toList.filter (·.2.writable?.isSome)
  if kernel.writablyMapped found.file || writers.any (fun (_, file) =>
      match file.target.testFile with
      | .is id => id == found.file
      | .isNot | .unknown => false) then
    refuseBefore (.refused Errno.ETXTBSY.val "executable file has a writer") chosen
  if writers.any (fun (_, file) => file.target.testFile matches .unknown) then
    liftM (throw (.gap "execve while a writable description outside the model is open") : SysM Unit)
  if kernel.fileMapped found.file then
    liftM (throw (.gap "execve of a mapped file whose opening mode is unknown") : SysM Unit)
  return found

private def launchFor (kernel : KernelData) (configuration : Loader.Configuration)
    (caller : Task) (process : Process) : Loader.Launch :=
  let cred := caller.credentials
  { toConfiguration := configuration, uid := cred.uid, euid := cred.euid, gid := cred.gid,
    egid := cred.egid, rawio := cred.capabilities.sysRawio, secure := cred.uid != cred.euid || cred.gid != cred.egid
    inherited := { limits := process.limits, backing := kernel.backing, fileSystem := kernel.fileSystem
                   nestedPidNamespace := kernel.hostFacts.nestedPidNamespace
                   unkillableCleared := process.unkillableCleared } }

structure PeerOrderChoice (peers : List Tid) where
  order : List Tid
  permutes : order.Perm peers
  deriving DecidableEq

def PeerOrderChoice.toAnswers {peers : List Tid} (choice : PeerOrderChoice peers) : List Answer :=
  choice.order.dropLast.map fun tid => .value tid.val

private def PeerOrderChoice.readFrom (peers : List Tid) :
    (count : Nat) → (ordered remaining : List Tid) → (ordered.reverse ++ remaining).Perm peers →
    SysM (PeerOrderChoice peers)
  | 0, ordered, remaining, permutes => return ⟨ordered.reverse ++ remaining, permutes⟩
  | count + 1, ordered, remaining, permutes => do
    let .value id ← readAnswer | throw (.input .invalid)
    let tid : Tid := ⟨id⟩
    if named : tid ∈ remaining then
      readFrom peers count (tid :: ordered) (remaining.erase tid) (by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ((List.perm_cons_erase named).symm.append_left _).trans permutes)
    else throw (.input .invalid)

def PeerOrderChoice.read (peers : List Tid) : SysM (PeerOrderChoice peers) :=
  readFrom peers (peers.length - 1) [] peers (List.Perm.refl peers)

private def runPeerSchedule (caller : Tid) (peers : List (Tid × Task)) : SysM Unit := do
  let writes := peers.any fun (_, t) =>
    t.robustHead != 0 || t.clearChildTid != 0 || (t.phase matches .starting ..)
  let tids := peers.map (·.1)
  let cleanup ← if writes then PeerOrderChoice.order <$> PeerOrderChoice.read tids else pure tids
  for tid in cleanup do Exit.runStages tid [.cleanup, .release]
  for (tid, _) in peers do Exit.runStages tid [.notify]
  modifyKernel fun k => { k with current := some caller }

private def fatal (file : FileId) : SysM Outcome := do
  let pid := (← getCurrentTask).process
  modify fun ctx => { ctx with events := ctx.events ++ [.execLoaderDeath pid file] }
  modifyKernel (·.clearUnkillable pid)
  Exit.fatal pid (.killed Signal.SIGSEGV true)

private def refuse : Loader.Failure → SysM Outcome
  | .refused error _ => pure (.returns (BitVec.ofInt 64 (-Int.ofNat error)))
  | .unsupported reason => throw (.gap reason)
  | .killed _ => throw (.invariant "exec reported a fatal loader failure before commit")

def complete (work : PendingExec) : SysM Outcome := do
  let callerId ← getCurrent
  let caller ← getCurrentTask
  let kernel := (← get).kernel
  if !kernel.onlyThread callerId caller.process then
    throw (.invariant "an exec completes while its process has other threads")
  let leader := caller.process.leaderTid
  let kernel := if callerId == leader then kernel else
    kernel.reparentChildren (kernel.childrenOf callerId) (some leader)
  let observation := kernel.time.observations.get? (.threadCpu callerId)
  let times := kernel.time.observations.erase (.threadCpu callerId)
  let kernel := kernel.modifyProcess caller.process fun p => { p with exitedLeader := none, signalTarget := none }
  let kernel := { kernel with
    current := some leader, pendingExecs := kernel.pendingExecs.erase callerId
    namespaceReaper := if caller.process == .namespaceInit then leader else kernel.namespaceReaper
    tasks := (kernel.tasks.erase callerId).insert leader { caller with threadOrder := 0 }
    time.observations := observation.elim times (times.insert (.threadCpu leader)) }
  setKernel kernel
  Exit.cleanup leader caller (Exit.mmShared kernel leader caller)
  modifyCurrentTask fun t => Rseq.clear { t with robustHead := 0, clearChildTid := 0 }
  match work with
  | .killed file _ => fatal file
  | .install file executable input choice layout stackLimit interpreter =>
    if ← readIfNext (.error .ENOMEM) then return ← fatal file
    let kernel := (← get).kernel
    let files ← getFileTable
    let process ← getProcess
    let current ← getCurrentTask
    let files := if kernel.fileTableShared leader caller.fileTable then files.copy else files
    let filesId : FileTableId := ⟨1 + kernel.fileTables.foldl (fun n id _ => max n id.val) 0⟩
    let spaceId : AddressSpaceId := ⟨1 + kernel.spaces.foldl (fun n id _ => max n id.val) 0⟩
    let built := layout.image executable input choice kernel.backing (some file) interpreter
    let ignored := process.signalActions.foldl (fun mask sig action =>
      if action.handler == Signal.SIG_IGN then mask ||| Signal.bit sig else mask) 0
    let process := { process with
      limits := process.limits.insert RLIMIT_STACK stackLimit
      signalActions := (Process.afterExec {} ignored).signalActions }
    let cred := caller.credentials
    let task := { current with
      space := spaceId, fileTable := filesId, phase := .user
      credentials := { cred with
        suid := cred.euid, sgid := some cred.egid, fsuid := cred.euid, fsgid := cred.egid,
        capabilities := .empty, permittedCapabilities := .empty, keepCaps := false
        processLimitFlag := .clear }
      name := Loader.execName input.execfn
      signalStack := { flags := caller.signalStack.flags }, shstkFeaturesLocked := 0 }
    let kernel := { kernel with
      backing := built.backing, tasks := kernel.tasks.insert leader task
      processes := kernel.processes.insert caller.process process
      fileTables := kernel.fileTables.insert filesId files.closeOnExec
      spaces := kernel.spaces.insert spaceId built.space }
    let released ← liftM ((kernel.releaseDeparted [caller]).mapError Stop.gap)
    setReleased released
    return .executes (Loader.entryPoint executable choice interpreter) layout.stackPointer

def refusedForProcessLimit : String :=
  "execve refused for RLIMIT_NPROC after a change of the real user ID"

def execute (raw : RawArguments) : SysM Outcome := do
  let address := raw.arg1.toNat
  let limitFlag := (← getCurrentTask).credentials.processLimitFlag
  if limitFlag == .possible && (← peekError?) == some .EAGAIN then
    throw (.environment refusedForProcessLimit)
  let allocation ← Files.CopyPathAllocation.read
  if let .available := allocation then checkUserString address Files.pathMax
  let kernel := (← get).kernel
  let space ← getAddressSpace
  let path ← match Files.copyPath space kernel.backing address allocation with
    | .error error => return .returns error.toErrno.result
    | .copied path => pure path
  if limitFlag == .possible then
    modifyCurrentTask fun task => { task with credentials.processLimitFlag := .clear }
  let found ← match ← (openExecutable path none).run with
    | .error failure => return ← refuse failure
    | .ok found => pure found
  let caller ← getCurrentTask
  let process ← getProcess
  let configuration ← kernel.hostFacts.settings.configuration.require .execveConfiguration
  let launch := launchFor kernel configuration caller process
  let stackLimit ← launch.keptStackLimit.require .execveStackLimit
  let input ← match ← (input path raw.arg2.toNat raw.arg3.toNat launch.stackLimit
      (Loader.argumentCopyMayFail launch)).run with
    | .error error => return .returns error.result
    | .ok input => pure input
  modifyCurrentTask Rseq.scheduleRefresh
  if !caller.noNewPrivs && (found.metadata.mode &&& FileMode.S_ISUID != 0 ||
      found.metadata.mode &&& (FileMode.S_ISGID ||| FileMode.S_IXGRP) ==
        (FileMode.S_ISGID ||| FileMode.S_IXGRP)) then
    throw (.gap "execve with set-ID credentials")
  discard <| found.metadata.fileCapabilities.requireThat (· == false) .execveFileCapabilities
  if configuration.host.binfmtMisc then throw (.gap "execve with a binfmt_misc handler")
  let some contents := kernel.fileSystem.contents.get? found.file | throw (.gap "unknown executable file")
  let executable ← match Loader.readExecutableFile contents kernel.backing with
    | .error failure => return ← refuse failure
    | .ok executable => pure executable
  if ← readIfNext (.error .ENOEXEC) then return .returns Errno.ENOEXEC.result
  let mut interpreter := none
  if executable.interpreterHeader.isSome then
    if let some failure := executable.headerFailure then return ← refuse failure
    let path ← match executable.interpreterPath with
      | .error failure => return ← refuse failure
      | .ok path => pure path
    if let some path := path then
      let chosen ← readInterpreterOpenFailure?
      let interpreterFound ← match ← (openExecutable path (some chosen)).run with
        | .error failure => return ← refuse failure
        | .ok found => pure found
      match Loader.readInterpreterFile interpreterFound.file kernel.fileSystem kernel.backing with
      | .error failure@(.refused error _) =>
        if chosen.isSome && error != programHeaderReadError.val then throw (.input .invalid)
        return ← refuse failure
      | .error failure => return ← refuse failure
      | .ok opened =>
        if chosen.isSome then
          return ← refuse (.refused programHeaderReadError.val "interpreter program headers unreadable")
        interpreter := some opened
  if kernel.driverLeavesUnspecified (.execve caller.space) then
    throw (.gap "execve of a KVM VM's owning address space")
  let choice ← Choice.read executable
  let layout := Loader.layout executable input launch choice
  if interpreter.any (layout.interpreterBiasImpossible executable launch choice) then
    throw (.input .invalid)
  let work : PendingExec ← match layout.failure executable input launch choice interpreter with
    | none => pure (.install found.file executable input choice layout stackLimit interpreter)
    | some (.killed _) => pure (.killed found.file (interpreter.map (·.file)))
    | some reason => return ← refuse reason
  let callerId ← getCurrent
  if caller.credentials.uid == 0 || caller.credentials.euid == 0 ||
      caller.credentials.capabilities.bits != 0 || caller.credentials.permittedCapabilities.bits != 0 ||
      caller.credentials.ambientCapabilities.bits != 0 then
    throw (.gap "execve capability transition")
  let peers := (kernel.threadsInOrder caller.process).filter (·.1 != callerId)
  if peers.any (fun (_, t) => t.space != caller.space) then throw (.gap "execve peers in different address spaces")
  if peers.isEmpty then return ← complete work
  modifyCurrentTask fun t => { t with phase := .exec }
  modifyKernel fun k =>
    let k := peers.foldl (fun k (tid, t) => Exit.beginThread k tid t (.exited 0) false) k
    { k with pendingExecs := k.pendingExecs.insert callerId work }
  if let .yields ← Exit.YieldChoice.read then return .blocked
  runPeerSchedule callerId peers
  complete work

end LinuxUser.Syscalls.Execve
