import LinuxUser.Syscalls.UserMemory
import LinuxUser.Syscalls.Return
import LinuxUser.Syscalls.Time.Operations
import LinuxUser.Driver.Memory

namespace LinuxUser.Syscalls.Futex

def number : BitVec 64 := 202

structure Arguments where
  address : BitVec 64
  operation : BitVec 32
  value : BitVec 32
  timeoutOrCount : BitVec 64
  address2 : BitVec 64
  value3 : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1, raw.arg2.setWidth 32, raw.arg3.setWidth 32, raw.arg4, raw.arg5, raw.arg6.setWidth 32⟩

@[match_pattern] def FUTEX_WAIT : Nat := 0
@[match_pattern] def FUTEX_WAKE : Nat := 1
@[match_pattern] def FUTEX_REQUEUE : Nat := 3
@[match_pattern] def FUTEX_CMP_REQUEUE : Nat := 4
@[match_pattern] def FUTEX_WAKE_OP : Nat := 5
@[match_pattern] def FUTEX_LOCK_PI : Nat := 6
@[match_pattern] def FUTEX_UNLOCK_PI : Nat := 7
@[match_pattern] def FUTEX_TRYLOCK_PI : Nat := 8
@[match_pattern] def FUTEX_WAIT_BITSET : Nat := 9
@[match_pattern] def FUTEX_WAKE_BITSET : Nat := 10
@[match_pattern] def FUTEX_WAIT_REQUEUE_PI : Nat := 11
@[match_pattern] def FUTEX_CMP_REQUEUE_PI : Nat := 12
@[match_pattern] def FUTEX_LOCK_PI2 : Nat := 13

def FUTEX_PRIVATE_FLAG : BitVec 32 := 0x80

def FUTEX_CLOCK_REALTIME : BitVec 32 := 0x100

def FUTEX_CMD_MASK : BitVec 32 := ~~~(FUTEX_PRIVATE_FLAG ||| FUTEX_CLOCK_REALTIME)

def FUTEX_BITSET_MATCH_ANY : BitVec 32 := 0xffffffff

inductive Command where
  | wait (bitset : BitVec 32) (absolute : Bool)
  | wake (bitset : BitVec 32)
  | requeue (expected : Option (BitVec 32))
  | unsupported
  | unknown

structure Operation where
  command : Command
  isPrivate : Bool
  realtime : Bool

def Operation.decode (arguments : Arguments) : Operation :=
  let op := arguments.operation
  { command := match (op &&& FUTEX_CMD_MASK).toNat with
      | FUTEX_WAIT => .wait FUTEX_BITSET_MATCH_ANY false
      | FUTEX_WAKE => .wake FUTEX_BITSET_MATCH_ANY
      | FUTEX_REQUEUE => .requeue none
      | FUTEX_CMP_REQUEUE => .requeue (some arguments.value3)
      | FUTEX_WAIT_BITSET => .wait arguments.value3 true
      | FUTEX_WAKE_BITSET => .wake arguments.value3
      | FUTEX_WAKE_OP | FUTEX_LOCK_PI | FUTEX_UNLOCK_PI | FUTEX_TRYLOCK_PI
      | FUTEX_WAIT_REQUEUE_PI | FUTEX_CMP_REQUEUE_PI | FUTEX_LOCK_PI2 => .unsupported
      | _ => .unknown
    isPrivate := op &&& FUTEX_PRIVATE_FLAG != 0
    realtime := op &&& FUTEX_CLOCK_REALTIME != 0 }

def writableImagePage (mapping : AddressSpace.Mapping) : Bool :=
  mapping.kind == .elfImage && mapping.permissions.write

def lookup? (kernel : KernelData) (task : Task) (address : BitVec 64) (isPrivate : Bool) :
    Option (FutexKey × KernelData) := do
  guard (address.toNat % 4 == 0 && AddressSpace.isUserRange address.toNat 4)
  if isPrivate then return (.address task.space address.toNat true, kernel)
  let space ← kernel.space? task.space
  let mapping ← space.mappingAt? address.toNat
  let backing ← mapping.backing
  guard (kernel.backing.allocated backing)
  let offset := address.toNat % BackingStore.pageSize
  match mapping.kind with
  | .privateAnonymous =>
    guard mapping.permissions.write
    return (.address task.space address.toNat false, kernel)
  | .sharedAnonymous =>
    guard (mapping.permissions.allows .read)
    return (.backing backing offset, kernel)
  | .privateFile page =>
    if mapping.permissions.write then
      let kernel ← if mapping.fileState == .file then
          kernel.copyFilePage task.space (address.toNat / BackingStore.pageSize)
        else pure kernel
      return (.address task.space address.toNat false, kernel)
    guard (mapping.fileState == .file && mapping.permissions.allows .read)
    return (.file page offset, kernel)
  | .sharedFile page _ =>
    guard (mapping.permissions.allows .read)
    return (.file page offset, kernel)
  | .elfImage =>
    guard (writableImagePage mapping)
    return (.address task.space address.toNat false, kernel)
  | .other => none

def key? (kernel : KernelData) (task : Task) (address : BitVec 64)
    (isPrivate : Bool) : Option FutexKey :=
  (lookup? kernel task address isPrivate).map (·.1)

private def checkBacking (space : AddressSpace) (address : BitVec 64) : SysM Unit := do
  let kernel := (← get).kernel
  if (space.mappingAt? address.toNat).any fun mapping =>
      mapping.kind == .other || (mapping.kind == .elfImage && !mapping.permissions.write) then
    throw (.gap "futex backing")
  if (space.mappingAt? address.toNat).any fun mapping =>
      mapping.permissions.allows .read && kernel.pastEndMayBeMapped mapping then
    throw (.gap KernelData.pastEndGapReason)

private def wordAt (kernel : KernelData) (space : AddressSpace) (address : BitVec 64) :
    Option (BitVec 32) :=
  (space.readBytes kernel.backing address.toNat 4).map fun bytes =>
    BitVec.ofNat 32 (littleEndian bytes)

def waiters (kernel : KernelData) (key : FutexKey) (bitset : BitVec 32) : List Tid :=
  kernel.tasks.toList.filterMap fun (tid, task) => match task.phase with
    | .blocked _ (.futex wait) => if task.exitWork.isNone && wait.key == key && wait.bitset &&& bitset != 0 then some tid else none
    | _ => none

structure WaiterChoice (eligible : List Tid) (count : Nat) where
  selected : List Tid
  distinct : selected.Nodup
  waiting : ∀ tid ∈ selected, tid ∈ eligible
  full : selected.length = min count eligible.length
  deriving DecidableEq

def WaiterChoice.toAnswers {eligible : List Tid} {count : Nat}
    (choice : WaiterChoice eligible count) : List Answer :=
  choice.selected.map fun tid => .value tid.val

private def WaiterChoice.readFrom (eligible : List Tid) (count : Nat) :
    (remaining : Nat) → (selected : List Tid) → selected.Nodup → (∀ tid ∈ selected, tid ∈ eligible) →
    selected.length + remaining = min count eligible.length → SysM (WaiterChoice eligible count)
  | 0, selected, distinct, waiting, full => return ⟨selected, distinct, waiting, full⟩
  | remaining + 1, selected, distinct, waiting, full => do
    let .value id ← readAnswer | throw (.input .invalid)
    let tid : Tid := ⟨id⟩
    if fresh : tid ∈ eligible ∧ tid ∉ selected then
      readFrom eligible count remaining (selected ++ [tid])
        (List.nodup_append.2 ⟨distinct, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
          fun _ chosen _ added => List.mem_singleton.1 added ▸ fun same => fresh.2 (same ▸ chosen)⟩)
        (fun _ member => (List.mem_append.1 member).elim (waiting _) fun added =>
          List.mem_singleton.1 added ▸ fresh.1)
        (by simp only [List.length_append, List.length_singleton]; omega)
    else throw (.input .invalid)

def WaiterChoice.read (eligible : List Tid) (count : Nat) : SysM (WaiterChoice eligible count) :=
  readFrom eligible count (min count eligible.length) [] List.nodup_nil (fun _ => nomatch ·)
    (Nat.zero_add _)

private def wakeWaiter (kernel : KernelData) (tid : Tid) : KernelData :=
  kernel.modifyTask tid fun task => match task.phase with
    | .blocked entry (.futex _) => { task with phase := .parked (entry.complete 0) }
    | _ => task

def wake (key : FutexKey) (count : Nat) (bitset : BitVec 32 := FUTEX_BITSET_MATCH_ANY) :
    SysM Nat := do
  let { selected, .. } ← WaiterChoice.read (waiters (← get).kernel key bitset) count
  modifyKernel fun kernel => selected.foldl wakeWaiter kernel
  return selected.length

inductive KernelWakeChoice where
  | found
  | failed
  deriving DecidableEq

def KernelWakeChoice.toAnswers : KernelWakeChoice → List Answer
  | .found => [.flag true]
  | .failed => [.flag false]

def KernelWakeChoice.read : SysM KernelWakeChoice := do
  let .flag available ← readAnswer | throw (.input .invalid)
  return if available then .found else .failed

def wakeAt (address : BitVec 64) : SysM Unit := do
  if let .failed ← KernelWakeChoice.read then return
  let kernel := (← get).kernel
  let task ← getCurrentTask
  if let some space := kernel.space? task.space then checkBacking space address
  let some (key, kernel) := lookup? kernel task address false | throw (.input .invalid)
  setKernel kernel
  let _ ← wake key 1

private def requeue (source destination : FutexKey) (wakeCount requeueCount : Nat) :
    SysM Nat := do
  let { selected, .. } ←
    WaiterChoice.read (waiters (← get).kernel source FUTEX_BITSET_MATCH_ANY)
      (wakeCount + requeueCount)
  modifyKernel fun kernel =>
    (selected.drop wakeCount).foldl (fun kernel tid =>
      kernel.modifyTask tid fun task => match task.phase with
        | .blocked entry (.futex wait) => { task with phase := .blocked entry (.futex { wait with key := destination }) }
        | _ => task)
      ((selected.take wakeCount).foldl wakeWaiter kernel)
  return selected.length

private abbrev FutexM := ExceptT Errno SysM

private def fail {α : Type} (errno : Errno) : FutexM α :=
  throwThe Errno errno

inductive KeyChoice where
  | found
  | failed (error : Errno) (allowed : error = Errno.EFAULT ∨ error = Errno.ENOMEM)
  deriving DecidableEq

def KeyChoice.toAnswers : KeyChoice → List Answer
  | .found => [.value 0]
  | .failed error _ => [.error error]

def KeyChoice.read : SysM KeyChoice := do
  match ← readAnswer with
  | .value 0 => return .found
  | .error error =>
    if allowed : error = Errno.EFAULT ∨ error = Errno.ENOMEM then return .failed error allowed
    throw (.input .invalid)
  | _ => throw (.input .invalid)

private def resolveKey (address : BitVec 64) (isPrivate : Bool) : FutexM FutexKey := do
  if address.toNat % 4 != 0 then fail Errno.EINVAL
  if !AddressSpace.isUserRange address.toNat 4 then fail Errno.EFAULT
  let task ← getCurrentTask
  if !isPrivate then
    checkBacking (← getAddressSpace) address
    if let .failed error _ ← KeyChoice.read then fail error
  let some (key, kernel) := lookup? (← get).kernel task address isPrivate | fail Errno.EFAULT
  setKernel kernel
  return key

private def readDeadline (timeout : BitVec 64) (absolute realtime : Bool) :
    FutexM (Option Deadline) := do
  if timeout == 0 then return none
  let some time ← readUserTimeSpec timeout | fail Errno.EFAULT
  if time.seconds.toInt < 0 || !time.valid then fail Errno.EINVAL
  let duration := time.toKtime
  if absolute then
    return some ⟨if realtime then .realtime else .monotonic, duration⟩
  return some (← Time.deadlineIn .monotonic duration)

private def wait (address : BitVec 64) (isPrivate : Bool) (expected bitset : BitVec 32)
    (deadline : Option Deadline) : FutexM Outcome := do
  let key ← resolveKey address isPrivate
  let some actual ← readUser32 address | fail Errno.EFAULT
  if actual != expected then fail Errno.EAGAIN
  block (.futex ⟨key, address, expected, bitset, deadline⟩)

private def handle (arguments : Arguments) : FutexM Outcome := do
  let operation := Operation.decode arguments
  let deadline ← match operation.command with
    | .unsupported => throwThe Stop (.gap "futex operation")
    | .wait _ absolute => readDeadline arguments.timeoutOrCount absolute operation.realtime
    | _ => pure none
  if operation.realtime && !(operation.command matches .wait _ true) then fail Errno.ENOSYS
  match operation.command with
  | .wait bitset _ =>
    if bitset == 0 then fail Errno.EINVAL
    wait arguments.address operation.isPrivate arguments.value bitset deadline
  | .wake bitset =>
    if bitset == 0 then fail Errno.EINVAL
    let key ← resolveKey arguments.address operation.isPrivate
    let woken ← wake key (max 1 arguments.value.toInt.toNat) bitset
    return .returns (BitVec.ofNat 64 woken)
  | .requeue expected =>
    let requeueCount := (arguments.timeoutOrCount.setWidth 32).toInt
    if arguments.value.toInt < 0 || requeueCount < 0 then fail Errno.EINVAL
    let source ← resolveKey arguments.address operation.isPrivate
    let destination ← resolveKey arguments.address2 operation.isPrivate
    if let some expected := expected then
      let some actual ← readUser32 arguments.address | fail Errno.EFAULT
      if actual != expected then fail Errno.EAGAIN
    let total ← requeue source destination arguments.value.toNat requeueCount.toNat
    return .returns (BitVec.ofNat 64 total)
  | .unsupported | .unknown => fail Errno.ENOSYS

private def finish (body : FutexM Outcome) : SysM Outcome := do
  match ← body.run with
  | .ok outcome => return outcome
  | .error errno => return .returns errno.result

def execute (arguments : Arguments) : SysM Outcome :=
  finish (handle arguments)

def restart (saved : FutexWait) : SysM Outcome :=
  finish (wait saved.address saved.key.isPrivate saved.expected saved.bitset saved.deadline)

private def waiterSpaceMissing : Stop := .invariant "the futex waiter's address space is missing"

private def retry (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : FutexWait) :
    SysM (Option (BitVec 64)) := do
  let kernel := (← get).kernel
  let some space := kernel.space? task.space | throw waiterSpaceMissing
  if !wait.key.isPrivate then checkBacking space wait.address
  checkUserAccessFor task .read wait.address.toNat 4
  let some (key, kernel) := lookup? kernel task wait.address wait.key.isPrivate
    | throw (.input .invalid)
  let some space := kernel.space? task.space | throw waiterSpaceMissing
  let some word := wordAt kernel space wait.address | throw (.input .invalid)
  setKernel kernel
  if word != wait.expected then return some Errno.EAGAIN.result
  modifyKernel fun kernel => kernel.modifyTask tid fun task =>
    { task with phase := .blocked entry (.futex { wait with key }) }
  return none

inductive ResumeChoice (signalPending : Bool) where
  | retries (unsignalled : signalPending = false)
  | woken
  | timedOut
  | failed (error : Errno) (allowed : error = Errno.EFAULT ∨ error = Errno.ENOMEM)
    (unsignalled : signalPending = false)
  deriving DecidableEq

def ResumeChoice.toAnswers {signalPending : Bool} : ResumeChoice signalPending → List Answer
  | .retries _ => [.ok]
  | .woken => [.value 0]
  | .timedOut => [.flag true]
  | .failed error .. => [.error error]

def ResumeChoice.read (signalPending : Bool) : SysM (ResumeChoice signalPending) := do
  match ← readAnswer with
  | .ok =>
    if unsignalled : signalPending = false then return .retries unsignalled
    throw (.input .invalid)
  | .value 0 => return .woken
  | .flag true => return .timedOut
  | .error error =>
    if unsignalled : signalPending = false then
      if allowed : error = Errno.EFAULT ∨ error = Errno.ENOMEM then
        return .failed error allowed unsignalled
    throw (.input .invalid)
  | _ => throw (.input .invalid)

def interrupt (wait : FutexWait) : Errno :=
  if wait.deadline.isSome then Errno.ERESTART_RESTARTBLOCK else Errno.ERESTARTSYS

def resume (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : FutexWait) :
    SysM (BitVec 64) := do
  let result ← match ← ResumeChoice.read task.signalPending with
    | .retries _ =>
      let some result ← retry tid task entry wait | return 0
      pure result
    | .woken => pure 0
    | .timedOut => do
      Time.readExpiry wait.deadline
      pure Errno.ETIMEDOUT.result
    | .failed error .. => pure error.result
  modifyKernel fun kernel => kernel.modifyTask tid fun task =>
    { task with phase := .parked (entry.complete result) }
  return result

end LinuxUser.Syscalls.Futex
