import LinuxUser.Loader
import LinuxUser.Attempt
import LinuxUser.ProcessExit
import LinuxUser.Syscalls
import LinuxUser.Seccomp
import LinuxUser.Signal.Trap

namespace LinuxUser

open X86.Syntax (Reg)

namespace Engine

private def killProcessStep (s : KernelState) (pid : ProcessId) (status : ExitStatus)
    (events : List Event := []) (forced := false) : Step.Result :=
  let kernel := if forced then s.external.clearUnkillable pid else s.external
  match Syscalls.runOutcome kernel [] (Syscalls.Exit.fatal pid status) with
  | .ok result => .next { s with external := result.kernel } (events ++ result.events)
  | .error stop => .ofStop .unsupportedForm stop

def forcedHandler (process : Process) (task : Task) (signal : Nat) : Option Signal.Action :=
  let action := process.action signal
  if Signal.member task.blockedSignals signal || action.handler == Signal.SIG_DFL ||
    action.handler == Signal.SIG_IGN then none else some action

def writeFrame (p : Machine.Platform) (s : KernelState) (t : Tid) (signal : Nat)
    (action : Signal.Action) (info : Signal.Info) (events : List Event)
    (growths : Signal.Frame.Growths) :
    Except (KernelData × Signal.Frame.Growths) (Step.Result × Signal.Frame.Growths) :=
  if s.CR4.OSXSAVE == 1 || s.CR4.CET == 1 then
    .ok (.gap (.feature "signal delivery with XSAVE or CET"), growths) else
  match Rseq.refresh s.external t with
  | .error stop => .ok (.ofStop .unsupportedForm stop, growths)
  | .ok external =>
    match Signal.Frame.deliver p { s with external } action info growths with
    | .error (.gap reason) => .ok (.gap (.feature reason), growths)
    | .error (.failed kernel growths) => .error (kernel, growths)
    | .ok (entered, growths) =>
      let kernel := (Signal.Frame.delivered entered.external t signal action).modifyTask t
        fun task => { task with phase := .user }
      .ok (.next { entered with external := kernel } events, growths)

def forceSigsegv (kernel : KernelData) (t : Tid) (fatal : Bool) : KernelData :=
  match kernel.task? t with
  | none => kernel
  | some task =>
    let action := ((kernel.process? task.process).map (·.action Signal.SIGSEGV)).getD {}
    let blocked := Signal.member task.blockedSignals Signal.SIGSEGV
    let reset := fatal || blocked || action.handler == Signal.SIG_IGN
    if !(reset || action.handler == Signal.SIG_DFL) then kernel else
    ((kernel.clearUnkillable task.process).modifyProcess task.process fun process => { process with
      signalActions := if reset then process.signalActions.insert Signal.SIGSEGV
        { action with handler := Signal.SIG_DFL } else process.signalActions }).modifyTask t fun task => { task with
      blockedSignals := task.blockedSignals &&& ~~~(Signal.bit Signal.SIGSEGV) }

def forcedSigsegvInfo : Signal.Info :=
  { number := Signal.SIGSEGV, code := BitVec.ofNat 32 Signal.SI_KERNEL, address := 0 }

def enterHandlerGrowing (p : Machine.Platform) (s : KernelState) (t : Tid) (signal : Nat)
    (action : Signal.Action) (info : Signal.Info) (events : List Event)
    (growths : Signal.Frame.Growths) : Step.Result × Signal.Frame.Growths :=
  match writeFrame p s t signal action info events growths with
  | .ok entered => entered
  | .error (kernel, growths) =>
    let kernel := forceSigsegv (Signal.Frame.resetOneShot kernel t signal action) t
      (signal == Signal.SIGSEGV)
    let s := { s with external := kernel }
    match kernel.task? t with
    | none => (.reject, growths)
    | some task =>
    match kernel.process? task.process with
    | none => (.reject, growths)
    | some process =>
    let killBySegv := fun (s : KernelState) =>
      killProcessStep s task.process (.killed Signal.SIGSEGV true) events (forced := true)
    if task.pendingSignals.any (·.number == Signal.SIGSEGV) then
      (.next { s with external := kernel.setTask t { task with phase := .user } } events, growths)
    else
    match forcedHandler process task Signal.SIGSEGV with
    | none => (killBySegv s, growths)
    | some handler =>
      match writeFrame p s t Signal.SIGSEGV handler forcedSigsegvInfo events growths with
      | .ok entered => entered
      | .error (kernel, growths) => (killBySegv { s with external := kernel }, growths)

def enterHandler (p : Machine.Platform) (s : KernelState) (t : Tid) (signal : Nat)
    (action : Signal.Action) (info : Signal.Info) (events : List Event) : Step.Result :=
  (enterHandlerGrowing p s t signal action info events {}).1

def interruptedReturn (code : Syscalls.Errno) (action : Signal.Action) : Option (BitVec 64) :=
  if code == .ERESTART_RESTARTBLOCK || code == .ERESTARTNOHAND ||
      (code == .ERESTARTSYS && action.flags &&& Signal.SA_RESTART == 0) then
    some Syscalls.Errno.EINTR.result
  else none

def settleInterrupted (s : KernelState) (number : BitVec 64) (code : Syscalls.Errno)
    (action : Option Signal.Action) : KernelState :=
  let context := Machine.ThreadContext.capture s
  let settled := match action.bind (interruptedReturn code) with
    | some value => context.set .rax value
    | none =>
      let again := if code == Syscalls.Errno.ERESTART_RESTARTBLOCK then
          Syscalls.RestartSyscall.number else number
      { context.set .rax again with RIP := context.RIP - 2 }
  { settled.install s with Next_IP := settled.RIP }

private def finishSignalDelivery (s : KernelState) (events : List Event)
    (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result :=
  match interrupted with
  | some (number, code) => .next (settleInterrupted s number code none) events
  | none => .next s events

def deliverSignalsUpTo (p : Machine.Platform) (fuel : Nat) (s : KernelState) (t : Tid)
    (events : List Event) (interrupted : Option (BitVec 64 × Syscalls.Errno))
    (growths : Signal.Frame.Growths := {}) : Step.Result :=
  let finished :=
    let kernel := if (s.external.task? t).any (·.sharedSignalWake) then
      s.external.modifyTask t fun task => { task with sharedSignalWake := false }
      else s.external
    finishSignalDelivery { s with external := kernel } events interrupted
  match fuel with
  | 0 => finished
  | fuel + 1 =>
    match s.external.task? t with
    | none => finished
    | some task =>
    let shared := s.external.sharedForDelivery task
    match task.nextSignal? <|> task.nextSignal? shared with
    | none => finished
    | some info =>
    match s.external.process? task.process with
    | none => .reject
    | some process =>
    let action := process.action info.number
    let kernel := if task.pendingSignals.contains info then
        s.external.setTask t { task with pendingSignals := task.pendingSignals.erase info }
      else s.external.modifyProcess task.process fun p => { p with sharedPending := p.sharedPending.erase info }
    let kernel := kernel.modifyTask t fun task => { task with
      sharedSignalWake := !(task.unblockedSignals (kernel.sharedPending task)).isEmpty }
    let s := { s with external := kernel }
    if action.ignores info.number then deliverSignalsUpTo p fuel s t events interrupted growths
    else if action.handler != Signal.SIG_DFL then
      let s := match interrupted with
        | none => s
        | some (number, code) => settleInterrupted s number code (some action)
      match enterHandlerGrowing p s t info.number action info events growths with
      | (.next entered events, growths) => deliverSignalsUpTo p fuel entered t events none growths
      | (result, _) => result
    else if s.external.unkillable task.process && !Signal.unblockable info.number then
      deliverSignalsUpTo p fuel s t events interrupted growths
    else match Signal.defaultAction info.number with
      | .terminate core => killProcessStep s task.process (.killed info.number core) events
      | .ignore | .stop => .gap (.feature "a stop signal's default action")

def deliverSignals (p : Machine.Platform) (s : KernelState) (t : Tid) (events : List Event)
    (interrupted : Option (BitVec 64 × Syscalls.Errno) := none)
    (growths : Signal.Frame.Growths := {}) : Step.Result :=
  Rseq.onUserReturn t <| match s.external.task? t with
    | some task =>
      if task.signalPending then
        deliverSignalsUpTo p (task.pendingSignals.length + (s.external.sharedPending task).length)
          s t events interrupted growths
      else finishSignalDelivery s events interrupted
    | none => finishSignalDelivery s events interrupted

def trapped (p : Machine.Platform) (s : KernelState) {t : Tid} (ref : KernelData.TaskAt s.external t)
    (trap : Trap) (failing : List Nat := []) : Step.Result := Id.run do
  let some process := s.external.process? ref.task.process | return .reject
  if Signal.pastEndGap s.external ref.task trap then
    return .gap (.feature KernelData.pastEndGapReason)
  let some signal := if Signal.pastEndFault s.external ref.task trap then some Signal.SIGBUS
      else Signal.trapSignal trap s
    | return .gap (.feature s!"trap vector {trap.vector}")
  let some action := forcedHandler process ref.task signal
    | return killProcessStep s ref.task.process (.killed signal true) [.trap t trap] (forced := true)
  let some (info, fault) := Signal.trapInfo s ref.task trap signal
    | return .gap (.feature "signal metadata for this trap")
  let s := { s with external := s.external.modifyTask t fun task =>
    { task with signalFault := fault } }
  return match enterHandlerGrowing p s t signal action info [.trap t trap] { failing } with
    | (.next entered events, growths) => deliverSignals p entered t events none growths
    | (result, _) => result

def returnFromSyscall (entry : SyscallEntry) (value : BitVec 64) : Machine.ThreadContext :=
  entry.complete value

def syscallNumber (context : Machine.ThreadContext) : BitVec 64 :=
  ((context.get .rax).setWidth 32).setWidth 64

def syscallArguments (context : Machine.ThreadContext) : Syscalls.RawArguments where
  arg1 := context.get .rdi
  arg2 := context.get .rsi
  arg3 := context.get .rdx
  arg4 := context.get .r10
  arg5 := context.get .r8
  arg6 := context.get .r9

def restartCodeGap : String :=
  "a syscall that returns a restart code in one step, which signal delivery may settle"

def resumeSyscall (s : KernelState) {t : Tid} (call : KernelData.PendingSyscall s.external t)
    (context : Machine.ThreadContext) : KernelState :=
  { context.installUser s with
    external := s.external.setTask t { call.task with phase := .user } }

def completeSyscall (p : Machine.Platform) (s : KernelState) (t : Tid) (result : Syscalls.Result) : Step.Result :=
  Rseq.guardTransition s.external result.kernel fun () =>
  let disagrees := Step.Result.gap (.feature "a syscall outcome that disagrees with its caller's state")
  let resume := fun (restore : SyscallEntry → Machine.ThreadContext) =>
    match result.kernel.pendingSyscall? t with
    | none => disagrees
    | some caller =>
      Step.Result.next (resumeSyscall { s with external := result.kernel } caller
        (restore caller.entry)) result.events
  match result.outcome with
  | .returns value =>
    if (Syscalls.Errno.restartCode? value).isSome then
      let unsignalledCloneRestart :=
        match s.external.task? t with
        | some caller =>
          match caller.phase with
          | .syscall entry =>
            let number := syscallNumber entry.context
            (number == Syscalls.Clone.number || number == Syscalls.Fork.number) &&
              !s.external.hasOtherTask t && !s.external.hasUnblockedPending caller
          | _ => false
        | none => false
      if unsignalledCloneRestart then .gap (.environment Syscalls.Clone.unmodeledRestart)
      else .gap (.feature restartCodeGap)
    else
    match resume (returnFromSyscall · value) with
    | .next resumed events => deliverSignals p resumed t events
    | result => result
  | .executes entry stackPointer =>
    match result.kernel.current, result.kernel.currentTask?, s.external.task? t with
    | some tid, some caller, some before =>
      if caller.process != before.process || !caller.phase.isUser then disagrees else
      let fresh := (Loader.startThread p entry stackPointer).installUser { s with external := result.kernel }
      deliverSignals p fresh tid result.events
    | _, _, _ => disagrees
  | .restores context fpstate =>
    match resume (fun _ => context) with
    | .next resumed events =>
      match Signal.Frame.restoreFp p resumed fpstate with
      | .ok restored => deliverSignals p restored t events
      | .error reason => .gap (.feature reason)
    | result => result
  | .blocked =>
    if result.kernel.pendingExecs.contains t && result.kernel.current == some t then
      .next { s with external := { result.kernel with current := none } } result.events
    else match result.kernel.task? t with
    | some { phase := .blocked _ _, .. } =>
      if result.kernel.current != some t then disagrees else
      let kernel := Rseq.scheduleRefreshFor result.kernel t
      .next { s with external := { kernel with current := none } } result.events
    | _ => disagrees
  | .exits =>
    if (result.kernel.task? t).any (·.exitWork.isNone) || result.kernel.current.isSome then disagrees else
    .next { s with external := result.kernel } result.events

def seccompVerdict (s : KernelData) {t : Tid} (call : KernelData.PendingSyscall s t) :
    Seccomp.Verdict :=
  match call.task.seccompFilters with
  | [] => .allow
  | filters =>
    let context := call.entry.context
    let arguments := syscallArguments context
    Seccomp.check filters (syscallNumber context) call.entry.returnPoint.rip
      [arguments.arg1, arguments.arg2, arguments.arg3, arguments.arg4, arguments.arg5,
        arguments.arg6] (s.onlyLiveThread t call.task.process)

def cpuInfo (p : Machine.Platform) : Syscalls.CpuInfo where
  vendor := .ofOption p.cpuVendor

def replySyscall (p : Machine.Platform) (s : KernelState) {t : Tid} (call : KernelData.PendingSyscall s.external t)
    (answers : List Syscalls.Answer) : Step.Result :=
  let context := call.entry.context
  let number := syscallNumber context
  let arguments := syscallArguments context
  let kill := fun _ : Unit =>
    killProcessStep s call.task.process (.killed Signal.SIGSYS true) (forced := true)
  match seccompVerdict s.external call with
  | .allow =>
    match Syscalls.execute s.external number arguments answers (cpuInfo p) with
    | .error stop => .ofStop (.syscall number.toNat) stop
    | .ok result => completeSyscall p s t result
  | .returns value =>
    if !answers.isEmpty then .reject else
    if (Syscalls.Errno.restartCode? value).isSome then .gap (.feature restartCodeGap) else
    deliverSignals p (resumeSyscall s call (returnFromSyscall call.entry value)) t []
  | .trap data =>
    if !answers.isEmpty then .reject else
    match s.external.process? call.task.process with
    | none => .reject
    | some process =>
    match forcedHandler process call.task Signal.SIGSYS with
    | none => kill ()
    | some action =>
      let rax := context.get .rax
      let resumed := resumeSyscall s call (returnFromSyscall call.entry rax)
      let resumed := match Syscalls.Errno.restartCode? rax with
        | some code => settleInterrupted resumed rax code (some action)
        | none => resumed
      match enterHandler p resumed t Signal.SIGSYS action
        { number := Signal.SIGSYS, code := BitVec.ofNat 32 Signal.SYS_SECCOMP
          address := call.entry.returnPoint.rip, errno := BitVec.ofNat 32 data
          syscall := number.setWidth 32
          arch := BitVec.ofNat 32 Seccomp.AUDIT_ARCH_X86_64.toNat } [] with
      | .next entered events => deliverSignals p entered t events
      | result => result
  | .killProcess => if !answers.isEmpty then .reject else kill ()
  | .killThread =>
    if !answers.isEmpty then .reject else
    let kernel := Syscalls.Exit.beginThread s.external t call.task (.killed Signal.SIGSYS false)
    .next { s with external := { kernel with current := none } } []

def enterSyscall (s : KernelState) {t : Tid} (ref : KernelData.UserExecution s.external t) : Step.Result :=
  let entry : SyscallEntry := ⟨Machine.ThreadContext.capture s⟩
  .next { s with external := s.external.setTask t { ref.task with phase := .syscall entry } } []

def schedule (p : Machine.Platform) (s : KernelState) (t : Tid) : Step.Result := Id.run do
  let mut kernel := s.external
  let some ref := kernel.taskAt? t | return .reject
  let target := ref.task
  if kernel.current == some t then
    return match target.phase with
      | .user | .syscall _ | .starting _ _ | .exiting _ | .exec => .next s []
      | .parked _ | .trapped _ | .blocked _ _ | .interrupted _ _ => .reject
  let exiting := (kernel.process? target.process).bind (·.groupExit)
  let exec := target.phase == .exec
  if exec && exiting.isNone && !kernel.onlyThread t target.process then return .reject
  let (incoming, interrupted) ← match target.phase with
    | .parked context => pure (some context, none)
    | .interrupted entry code =>
      pure (some (entry.complete code.result), some (entry.context.get .rax, code))
    | .starting _ _ | .exiting _ | .exec => pure (none, none)
    | .blocked _ _ => if exiting.isSome then pure (none, none) else return .reject
    | .user | .syscall _ | .trapped _ => return .reject
  if let some current := kernel.current then
    let some task := kernel.task? current | return .reject
    match task.phase with
    | .user =>
      let outgoing := Machine.ThreadContext.capture s
      if outgoing.inShadow then return .reject
      if Machine.debugPending s then return .gap (.feature "a pending debug trap")
      if s.CPL != 3 then return .reject
      kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
    | .starting _ _ | .exiting _ | .exec => pure ()
    | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
  kernel := { kernel with current := some t }
  if target.exitWork.isSome then return .next { s with external := kernel } []
  if let some status := exiting then
    match killProcessStep { s with external := kernel } target.process status with
    | .next next events =>
      if (next.external.task? t).any (·.exitWork.isSome) then
        return .next { next with external.current := some t } events
      return .next next events
    | result => return result
  match incoming with
  | none => return .next { s with external := kernel } []
  | some context =>
    kernel := kernel.setTask t { target with phase := .user }
    return deliverSignals p { context.installUser s with external := kernel } t [] interrupted

def step (p : Machine.Platform) (s : KernelState) (decision : Decision)
    (accelerators : Attempt.Accelerators := fun _ _ => {}) : Step.Result :=
  let kernel := s.external
  let runChecked (body : Syscalls.SysM (BitVec 64)) (answers : List Syscalls.Answer)
      (onOk : Syscalls.Result → Step.Result) : Step.Result :=
    match Syscalls.run kernel answers body (cpuInfo p) with
    | .error stop => .ofStop .unsupportedForm stop
    | .ok result => Rseq.guardTransition kernel result.kernel fun () => onOk result
  if kernel.current.isNone && kernel.notifyingChild.isSome then
    match decision with
    | .reply answers =>
      match kernel.notifyParent answers with
      | some (next, events) => .next { s with external := next } events
      | none => .reject
    | _ => .reject
  else match decision with
  | .reapExternal pid =>
    match kernel.reapExternal pid with
    | some next => .next { s with external := next } []
    | none => .reject
  | .schedule t => schedule p s t
  | .run inputs =>
    match kernel.current with
    | none => .reject
    | some t =>
      match kernel.userExecution? t with
      | none => .reject
      | some task =>
        match Attempt.run p s task inputs accelerators with
        | .reject => .reject
        | .completed after => .next after []
        | .syscall after =>
          match after.external.userExecution? t with
          | none => .gap (.step "the syscall successor lost its user task")
          | some caller => enterSyscall after caller
        | .trap trap after =>
          match after.external.taskAt? t with
          | none => .gap (.step "the trap successor lost its task")
          | some caller => trapped p after caller trap inputs.failingFrameGrowths
        | .gap g => .gap g
  | .reply answers =>
    match kernel.current with
    | none => .reject
    | some t =>
      match kernel.pendingSyscall? t with
      | some call => replySyscall p s call answers
      | none =>
        let advance := fun (body : Syscalls.SysM Syscalls.Outcome) =>
          match Syscalls.runOutcome kernel answers body (cpuInfo p) with
          | .ok result => completeSyscall p s t result
          | .error stop => .ofStop .unsupportedForm stop
        match (kernel.task? t).map (fun task : Task => task.phase) with
        | some (.exiting work) => advance (Syscalls.advanceExit work)
        | some .exec => advance Syscalls.finishExec
        | some (.starting context address) =>
          runChecked (Syscalls.Clone.start address) answers fun result =>
            deliverSignals p { context.installUser s with
              external := result.kernel.modifyTask t fun task => { task with phase := .user } } t result.events
        | _ => .reject

  | .resume tid answers =>
    if (kernel.task? tid).any (fun t => t.exitWork.isSome || (kernel.process? t.process).any (·.groupExit.isSome)) then .reject else
    let held := match kernel.currentTask? with
      | some task => match task.phase with
        | .syscall _ | .trapped _ => true
        | .user => (Machine.ThreadContext.capture s).inShadow
        | .parked _ | .starting _ _ | .blocked _ _ | .interrupted _ _ | .exiting _ | .exec => false
      | none => false
    if held then .reject else
    runChecked (Syscalls.resume tid) answers fun result =>
      .next { s with external := result.kernel } result.events
  | .trigger file answers =>
    runChecked (Syscalls.trigger file) answers fun result =>
      .next { s with external := result.kernel } result.events
  | .network socket event =>
    runChecked (Syscalls.network socket event) [] fun result =>
      .next { s with external := result.kernel } result.events
  | .externalPipeEnd id =>
    runChecked (Syscalls.externalPipeEnd id) [] fun result =>
      .next { s with external := result.kernel } result.events

def trace (p : Machine.Platform) (s : KernelState) : List Decision → Step.Result
  | [] => .next s []
  | decision :: rest =>
    if s.external.tasks.isEmpty then .next s [] else
    match step p s decision with
    | .next s' events =>
      match trace p s' rest with
      | .next s'' events' => .next s'' (events ++ events')
      | other => other
    | other => other

end Engine

end LinuxUser
