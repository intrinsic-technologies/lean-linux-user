import LinuxUser.Signal.Pending
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.RtSigaction

def number : BitVec 64 := 13

structure Arguments where
  signal : BitVec 32
  action : BitVec 64
  oldAction : BitVec 64
  size : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2, raw.arg3, raw.arg4⟩

def decode (bytes : List UInt8) : Signal.Action :=
  let word := fun index => BitVec.ofNat 64 (littleEndianAt bytes (8 * index) 8)
  ⟨word 0, word 1, word 2, word 3⟩

def encode (action : Signal.Action) : List UInt8 :=
  [action.handler, action.flags, action.restorer, action.mask].flatMap
    (littleEndianBytes ·.toNat 8)

def reported (process : Process) (signal : Nat) : Signal.Action :=
  let action := if Signal.unblockable signal then {} else process.action signal
  { action with flags := action.flags &&& Signal.UAPI_SA_FLAGS }

def install (signal : Nat) (action : Signal.Action) : SysM Unit := do
  let current ← getCurrent
  let caller ← getCurrentTask
  let discards := action.ignores signal
  let kernel := (← get).kernel
  if discards && kernel.tasks.toList.any (fun (tid, task) =>
      tid != current && task.process == caller.process &&
        (kernel.deliverableSignals task).any (·.number == signal)) then
    throw (.gap "discarding a signal another thread is about to take")
  modifyKernel fun kernel =>
    let kernel := kernel.modifyProcess caller.process fun process =>
      { process with
        signalActions := process.signalActions.insert signal action
        sharedPending := if discards then process.sharedPending.filter (·.number != signal)
          else process.sharedPending }
    if !discards then kernel else { kernel with tasks := kernel.tasks.map fun _ task =>
      if task.process != caller.process then task
      else { task with pendingSignals := task.pendingSignals.filter (·.number != signal) } }

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.size.toNat != Signal.maskSize then return Errno.EINVAL.result
  let action ← if arguments.action == 0 then pure none else do
    let some bytes ← readUserBytes arguments.action 32 | return Errno.EFAULT.result
    pure (some (decode bytes).filtered)
  let signal := arguments.signal.toNat
  let changeable := 1 ≤ signal && signal ≤ Signal.NSIG && !(action.isSome && Signal.unblockable signal)
  if !changeable then return Errno.EINVAL.result
  let process ← getProcess
  let old := if arguments.oldAction == 0 then none else some (reported process signal)
  if let some action := action then install signal action
  if let some old := old then
    if !(← writeUserBytes arguments.oldAction (encode old) (checkFullRange := true)) then
      return Errno.EFAULT.result
  return 0

end LinuxUser.Syscalls.RtSigaction
