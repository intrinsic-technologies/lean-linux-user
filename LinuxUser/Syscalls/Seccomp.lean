import LinuxUser.Seccomp
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Seccomp

open LinuxUser.Seccomp

def number : BitVec 64 := 317

structure Arguments where
  operation : BitVec 32
  flags : BitVec 32
  args : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32, raw.arg3⟩

inductive FilterAllocation where
  | allocated
  | outOfMemory
  deriving DecidableEq

def FilterAllocation.toAnswers : FilterAllocation → List Answer
  | .allocated => [.ok]
  | .outOfMemory => [.error Errno.ENOMEM]

def FilterAllocation.read : SysM FilterAllocation := do
  return if ← readSucceedsOr Errno.ENOMEM then .allocated else .outOfMemory

inductive Compilation where
  | compiled (jitted : Bool)
  | failed (error : Errno) (allowed : error = Errno.ENOMEM ∨ error = Errno.ENOTSUPP)
  deriving DecidableEq

def Compilation.toAnswers : Compilation → List Answer
  | .compiled jitted => [.flag jitted]
  | .failed error _ => [.error error]

def Compilation.read : SysM Compilation := do
  match ← readAnswer with
  | .flag jitted => return .compiled jitted
  | .error error =>
    if allowed : error = Errno.ENOMEM ∨ error = Errno.ENOTSUPP then return .failed error allowed
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

private def pathLength (filters : List Bpf.Filter) (length : Bpf.Filter → Nat) : Nat :=
  filters.foldl (fun total filter => total + length filter) 0 + 4 * (filters.length - 1)

private def knownActions : List UInt32 :=
  [SECCOMP_RET_KILL_PROCESS, SECCOMP_RET_KILL_THREAD, SECCOMP_RET_TRAP, SECCOMP_RET_ERRNO,
    SECCOMP_RET_USER_NOTIF, SECCOMP_RET_TRACE, SECCOMP_RET_LOG, SECCOMP_RET_ALLOW]

def setModeStrict : SysM (BitVec 64) := do
  if !(← getCurrentTask).seccompFilters.isEmpty then return Errno.EINVAL.result
  throw (.gap "seccomp strict mode")

def setModeFilter (flags : Nat) (args : BitVec 64) : SysM (BitVec 64) := do
  let has (flag : Nat) := flags &&& flag != 0
  if flags > SECCOMP_FILTER_FLAG_MASK then return Errno.EINVAL.result
  if has SECCOMP_FILTER_FLAG_TSYNC && has SECCOMP_FILTER_FLAG_NEW_LISTENER &&
      !has SECCOMP_FILTER_FLAG_TSYNC_ESRCH then return Errno.EINVAL.result
  if has SECCOMP_FILTER_FLAG_WAIT_KILLABLE_RECV && !has SECCOMP_FILTER_FLAG_NEW_LISTENER then
    return Errno.EINVAL.result
  if has SECCOMP_FILTER_FLAG_NEW_LISTENER then throw (.gap "SECCOMP_FILTER_FLAG_NEW_LISTENER")
  let task ← getCurrentTask
  if has SECCOMP_FILTER_FLAG_TSYNC &&
      !(← get).kernel.onlyThread (← getCurrent) task.process then
    throw (.gap "SECCOMP_FILTER_FLAG_TSYNC while the process has other threads")
  let some header ← readUserBytes args 16 | return Errno.EFAULT.result
  let length := littleEndian (header.take 2)
  let address := littleEndian ((header.drop 8).take 8)
  if length == 0 || length > Bpf.BPF_MAXINSNS then return Errno.EINVAL.result
  if !task.noNewPrivs then throw (.gap "a seccomp filter without no_new_privs")
  if let .outOfMemory ← FilterAllocation.read then return Errno.ENOMEM.result
  if address == 0 then return Errno.EINVAL.result
  let some bytes ← readUserBytes (BitVec.ofNat 64 address) (8 * length)
    | return Errno.EFAULT.result
  let some filter := Bpf.Filter.ofProgram? (Bpf.decode bytes) | return Errno.EINVAL.result
  let jitted ← match ← Compilation.read with
    | .failed error _ => return error.result
    | .compiled jitted => pure jitted
  let blindingEnabled := (← get).kernel.bpfJitBlindingEnabled task.credentials
  let filters :=
    { filter with blinded := blindingEnabled == some true && jitted } :: task.seccompFilters
  let measure :=
    if blindingEnabled.isSome then Bpf.Filter.countedLength else Bpf.Filter.convertedLength
  if pathLength filters measure > MAX_INSNS_PER_PATH then return Errno.ENOMEM.result
  if blindingEnabled.isNone && pathLength filters Bpf.Filter.blindedLength > MAX_INSNS_PER_PATH then
    throw (.gap "seccomp filters that constant blinding could make too long")
  modifyCurrentTask fun task => { task with seccompFilters := filters }
  return 0

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let operation := arguments.operation.toNat
  let flags := arguments.flags.toNat
  if operation == SECCOMP_SET_MODE_STRICT then
    if flags != 0 || arguments.args != 0 then return Errno.EINVAL.result
    setModeStrict
  else if operation == SECCOMP_SET_MODE_FILTER then setModeFilter flags arguments.args
  else if operation == SECCOMP_GET_ACTION_AVAIL then
    if flags != 0 then return Errno.EINVAL.result
    let some action ← readUser32 arguments.args | return Errno.EFAULT.result
    return if knownActions.contains action.toNat.toUInt32 then 0 else Errno.EOPNOTSUPP.result
  else if operation == SECCOMP_GET_NOTIF_SIZES then
    if flags != 0 then return Errno.EINVAL.result
    return if ← writeUserBytes arguments.args [80, 0, 24, 0, 64, 0] then 0 else Errno.EFAULT.result
  else return Errno.EINVAL.result

end LinuxUser.Syscalls.Seccomp
