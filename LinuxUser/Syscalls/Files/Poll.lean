import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.FileOperations
import LinuxUser.Syscalls.UserMemory
import LinuxUser.Syscalls.Time.Operations

namespace LinuxUser.Syscalls.Files.Poll

def number : BitVec 64 := 7

open LinuxUser.Poll

structure Arguments where
  entries : BitVec 64
  count : BitVec 32
  timeout : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1, raw.arg2.setWidth 32, raw.arg3.setWidth 32⟩

def entrySize : Nat := 8

def Entry.decode (bytes : List UInt8) : Entry :=
  ⟨BitVec.ofNat 32 (littleEndian (bytes.take 4)), BitVec.ofNat 16 (littleEndian ((bytes.drop 4).take 2))⟩

def readiness (kernel : KernelData) (table : FileTable) (entry : Entry) : SysM FileOperations.PollReadiness := do
  if entry.descriptor.toInt < 0 then return .determined 0
  let some descriptor ← Files.descriptorContext? kernel table entry.descriptor.toNat
    | return .determined POLLNVAL
  if descriptor.openFile.hasFlag Files.OpenFlags.O_PATH then return .determined POLLNVAL
  let filter := (entry.events &&& POLL_EVENTS) ||| POLLERR ||| POLLHUP
  FileOperations.pollReadiness kernel descriptor.openFile filter

structure ReventsChoice (filter : BitVec 16) where
  revents : BitVec 16
  within : revents &&& ~~~filter = 0
  deriving DecidableEq

def ReventsChoice.toAnswers {filter : BitVec 16} (choice : ReventsChoice filter) : List Answer :=
  [.value choice.revents.toNat]

def ReventsChoice.read (filter : BitVec 16) : SysM (ReventsChoice filter) := do
  let .value value ← readAnswer | throw (.input .invalid)
  if value ≥ 2 ^ 16 then throw (.input .invalid)
  let revents := BitVec.ofNat 16 value
  if within : revents &&& ~~~filter = 0 then return ⟨revents, within⟩
  throw (.input .invalid)

private def readEntries? (kernel : KernelData) (space : AddressSpace) (address count : Nat) :
    Option (List UInt8) :=
  if AddressSpace.isUserRange address (entrySize * count) then
    space.readBytes kernel.backing address (entrySize * count) else none

private def finish (address : Nat) (revents : List (BitVec 16))
    (failure : Option Errno := none) : SysM Outcome := do
  let count := revents.length
  let ready := (revents.filter (· != 0)).length
  let written ← readCount
  if written > count then throw (.input .invalid)
  let kernel := (← get).kernel
  if let some space := kernel.currentSpace? then
    checkShortCopyFault written
      (space.accessiblePrefix kernel.backing .write address (entrySize * count) / entrySize)
  if !AddressSpace.isUserRange address (entrySize * count) then return .returns Errno.EFAULT.result
  for (value, index) in (revents.take written).zipIdx do
    let some next := (← get).kernel.copyToUser (address + entrySize * index + 6)
        [UInt8.ofNat (value.toNat % 256), UInt8.ofNat (value.toNat / 256)]
      | throw (.input .invalid)
    setKernel next
  if written < count then failStore (BitVec.ofNat 64 (address + entrySize * written + 6)) 2
  return .returns <| if written < count then Errno.EFAULT.result
    else match failure with
      | some error => error.result
      | none => BitVec.ofNat 64 ready

private def registrations (entries : List Entry) : SysM (List (OpenFileId × Nat)) := do
  let table ← getFileTable
  let kernel := (← get).kernel
  let targets := entries.filterMap fun entry => do
    guard (entry.descriptor.toInt ≥ 0)
    let descriptor ← table.descriptors.get? entry.descriptor.toNat
    let file ← kernel.openFiles.openFiles.get? descriptor.openFileId
    guard (!file.hasFlag Files.OpenFlags.O_PATH)
    return (descriptor.openFileId, file)
  targets.filterMapM fun (id, file) => do
    if file.target.canPoll == some false then return none
    return some (id, ← FileOperations.pollWaitQueues file)

private def query (entries : List Entry) : SysM (List (BitVec 16) × Bool) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let readiness ← entries.mapM (readiness kernel table)
  let revents ← readiness.mapM fun entry => match entry with
    | .determined revents => pure revents
    | .chosen filter => ReventsChoice.revents <$> ReventsChoice.read filter
  return (revents, readiness.any (·.isChosen))

inductive CopyChoice (count : Nat) where
  | copied
  | failed (error : Errno)
    (allowed : (error = Errno.EFAULT ∧ count > 0) ∨ (error = Errno.ENOMEM ∧ count > N_STACK_PPS))
  deriving DecidableEq

def CopyChoice.toAnswers {count : Nat} : CopyChoice count → List Answer
  | .copied => []
  | .failed error _ => [.error error]

def CopyChoice.read (count : Nat) : SysM (CopyChoice count) := do
  let alone ← oneAnswerLeft
  match ← readLeadingError? fun error => (error = Errno.EFAULT ∧ count > 0) ∨
      (error = Errno.ENOMEM ∧ count > N_STACK_PPS ∧ alone = true) with
  | some ⟨error, allowed⟩ =>
    return .failed error (allowed.imp_right fun ⟨memory, beyond, _⟩ => ⟨memory, beyond⟩)
  | none => return .copied

inductive WaitAllocation (mayFail : Bool) where
  | allocated
  | outOfMemory (allowed : mayFail = true)
  deriving DecidableEq

def WaitAllocation.toAnswers {mayFail : Bool} : WaitAllocation mayFail → List Answer
  | .allocated => []
  | .outOfMemory _ => [.error Errno.ENOMEM]

def WaitAllocation.read (mayFail : Bool) : SysM (WaitAllocation mayFail) := do
  match ← readLeadingError? (strict := true) fun error => error = Errno.ENOMEM ∧ mayFail = true with
  | some ⟨_, allowed⟩ => return .outOfMemory allowed.2
  | none => return .allocated

private def poll (address count : Nat) (waits : Bool) (deadline : SysM (Option Deadline)) :
    SysM Outcome := do
  let limit ← Files.resourceLimit RLIMIT_NOFILE
  if count > limit.soft.toNat then return .returns Errno.EINVAL.result
  let kernel := (← get).kernel
  let space ← getAddressSpace
  checkUserAccess .read address (entrySize * count)
  checkUserAccess .write address (entrySize * count)
  if count > 0 && (readEntries? kernel space address (min count N_STACK_PPS)).isNone then
    return .returns Errno.EFAULT.result
  if let .failed error _ ← CopyChoice.read count then return .returns error.result
  let some bytes := if count = 0 then some [] else readEntries? kernel space address count
    | return .returns Errno.EFAULT.result
  let entries := (List.range count).map fun index => Entry.decode (bytes.drop (entrySize * index))
  let (revents, external) ← query entries
  let registered ← registrations entries
  let mayAllocate := external || (registered.map (·.2)).sum > N_INLINE_POLL_ENTRIES
  let ready := revents.any (· != 0)
  let waitFailed := match ← WaitAllocation.read (waits && mayAllocate && !ready) with
    | .outOfMemory _ => some Errno.ENOMEM
    | .allocated => none
  if ready || !waits || waitFailed.isSome then return ← finish address revents waitFailed
  block (.poll { entries, address, deadline := ← deadline
                 references := registered.flatMap fun (id, queues) => List.replicate queues id })

def execute (arguments : Arguments) : SysM Outcome :=
  poll arguments.entries.toNat arguments.count.toNat (arguments.timeout != 0)
    (if arguments.timeout.toInt > 0 then some <$> Time.deadlineAfter arguments.timeout.toNat
      else pure none)

def restart (saved : LinuxUser.Poll.Wait) : SysM Outcome :=
  poll saved.address saved.entries.length true (pure saved.deadline)

inductive ResumeChoice where
  | timedOut
  | rechecks
  deriving DecidableEq

def ResumeChoice.toAnswers : ResumeChoice → List Answer
  | .timedOut => [.flag true]
  | .rechecks => [.flag false]

def ResumeChoice.read : SysM ResumeChoice := do
  let .flag expired ← readAnswer | throw (.input .invalid)
  return if expired then .timedOut else .rechecks

def resume (wait : LinuxUser.Poll.Wait) : SysM Outcome := do
  checkUserAccess .write wait.address (entrySize * wait.entries.length)
  let expired := (← ResumeChoice.read) == .timedOut
  if expired then Time.readExpiry wait.deadline
  let (revents, _) ← query wait.entries
  let ready := revents.any (· != 0)
  if !ready && (← getCurrentTask).signalPending then
    throw (.input .invalid)
  if expired || ready then return ← finish wait.address revents
  block (.poll wait)

def interrupt (wait : LinuxUser.Poll.Wait) : SysM Outcome := do
  checkUserAccess .write wait.address (entrySize * wait.entries.length)
  let (revents, _) ← query wait.entries
  if revents.any (· != 0) then throw (.input .invalid)
  finish wait.address revents (some Errno.ERESTART_RESTARTBLOCK)

end LinuxUser.Syscalls.Files.Poll
