import LinuxUser.Syscalls.UserMemory
import LinuxUser.Syscalls.Return
import LinuxUser.Rseq
import X86.Helpers.Null_Segment
import X86.Helpers.Set_Segment_Base
import LinuxUser.Driver.Process

namespace LinuxUser.Syscalls.Clone

def number : BitVec 64 := 56

structure Arguments where
  flags : BitVec 32
  stack : BitVec 64
  parentTid : BitVec 64
  childTid : BitVec 64
  tls : BitVec 64
  deriving DecidableEq

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2, raw.arg3, raw.arg4, raw.arg5⟩

def CSIGNAL : BitVec 32 := 0xff
def CLONE_VM : BitVec 32 := 0x100
def CLONE_FS : BitVec 32 := 0x200
def CLONE_FILES : BitVec 32 := 0x400
def CLONE_SIGHAND : BitVec 32 := 0x800
def CLONE_PARENT : BitVec 32 := 0x8000
def CLONE_THREAD : BitVec 32 := 0x10000
def CLONE_SYSVSEM : BitVec 32 := 0x40000
def CLONE_SETTLS : BitVec 32 := 0x80000
def CLONE_PARENT_SETTID : BitVec 32 := 0x100000
def CLONE_CHILD_CLEARTID : BitVec 32 := 0x200000
def CLONE_DETACHED : BitVec 32 := 0x400000
def CLONE_UNTRACED : BitVec 32 := 0x800000
def CLONE_CHILD_SETTID : BitVec 32 := 0x1000000
def CLONE_NEWUSER : BitVec 32 := 0x10000000
def CLONE_NEWPID : BitVec 32 := 0x20000000

def modeledFlags : BitVec 32 :=
  CSIGNAL ||| CLONE_VM ||| CLONE_FS ||| CLONE_FILES ||| CLONE_SIGHAND ||| CLONE_PARENT |||
  CLONE_THREAD ||| CLONE_SYSVSEM ||| CLONE_SETTLS ||| CLONE_PARENT_SETTID |||
  CLONE_CHILD_CLEARTID ||| CLONE_DETACHED ||| CLONE_UNTRACED ||| CLONE_CHILD_SETTID

def Arguments.has (arguments : Arguments) (flag : BitVec 32) : Bool :=
  arguments.flags &&& flag != 0

def Arguments.isFork (arguments : Arguments) : Bool :=
  let tidFlags := CLONE_PARENT_SETTID ||| CLONE_CHILD_SETTID ||| CLONE_CHILD_CLEARTID
  arguments.flags &&& ~~~tidFlags == BitVec.ofNat 32 Signal.SIGCHLD

def start (address : BitVec 64) : SysM (BitVec 64) := growingStacks do
  let tid ← getCurrent
  if address != 0 then
    let _ ← writeUser32 address (BitVec.ofNat 32 tid.val)
  return 0

def copyRefused (kernel : KernelData) (arguments : Arguments) (files : FileTable) : Bool :=
  !arguments.has CLONE_FILES && kernel.descriptorCeilingNat.any files.copyRefused

def failureErrnos (arguments : Arguments) : List Errno :=
  [Errno.ENOMEM, Errno.EAGAIN, Errno.EINVAL] ++
    (if arguments.has CLONE_FILES then [] else [Errno.EMFILE])

def mayFailWith (arguments : Arguments) (error : Errno) : Bool :=
  (failureErrnos arguments).contains error || Errno.restartCodes.contains error

def unmodeledRestart : String :=
  "clone interrupted with a restart code while no other task exists and no unblocked signal is queued"

def unmodeledFailure : String :=
  "a clone failure with an errno outside ENOMEM, EAGAIN, EINVAL and, for a copied descriptor table, EMFILE"

inductive Choice (kernel : KernelData) (arguments : Arguments) (files : FileTable) where
  | created (tid : Tid) (valid : 1 < tid.val ∧ tid.val < pidMaxLimit)
    (unused : kernel.pidInUse tid = false) (copied : copyRefused kernel arguments files = false)
  | failed (error : Errno) (allowed : mayFailWith arguments error = true)
  deriving DecidableEq

def Choice.toAnswers {kernel : KernelData} {arguments : Arguments} {files : FileTable} :
    Choice kernel arguments files → List Answer
  | .created tid .. => [.value tid.val]
  | .failed error _ => [.error error]

def Choice.read (kernel : KernelData) (arguments : Arguments) (files : FileTable) :
    SysM (Choice kernel arguments files) := do
  match ← readAnswer with
  | .error error =>
    if allowed : mayFailWith arguments error = true then return .failed error allowed
    else if !(← noAnswerLeft) then throw (.input .extra)
    else throw (.environment unmodeledFailure)
  | .value id =>
    if valid : 1 < id ∧ id < pidMaxLimit then
      if unused : kernel.pidInUse ⟨id⟩ = false then
        if copied : copyRefused kernel arguments files = false then
          return .created ⟨id⟩ valid unused copied
    throw (.input .invalid)
  | _ => throw (.input .invalid)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if (arguments.has CLONE_THREAD && !arguments.has CLONE_SIGHAND) ||
      (arguments.has CLONE_SIGHAND && !arguments.has CLONE_VM) then
    return Errno.EINVAL.result
  let caller ← getCurrentTask
  if arguments.has CLONE_PARENT && (← get).kernel.unkillable caller.process then
    return Errno.EINVAL.result
  if arguments.has CLONE_THREAD && (arguments.has CLONE_NEWUSER || arguments.has CLONE_NEWPID) then
    return Errno.EINVAL.result
  let fork := arguments.isFork
  if (!arguments.has CLONE_THREAD && !fork) || arguments.flags &&& ~~~modeledFlags != 0 then
    throw (.gap "clone mode or flags")
  let parent ← getCurrentTask
  let entry ← getSyscallEntry
  let process ← getProcess
  let space ← getAddressSpace
  let kernel := (← get).kernel
  if fork && kernel.driverLeavesUnspecified .fork then
    throw (.gap "fork with KVM VM state")
  let files ← getFileTable
  let fs ← getFsContext
  match ← Choice.read kernel arguments files with
  | .failed error _ => return error.result
  | .created tid .. =>
    let id := tid.val
    if arguments.has CLONE_SETTLS && arguments.tls.toNat ≥ Memory.Range.taskSize then
      return Errno.EPERM.result
    let mut context := entry.context
    if arguments.stack != 0 then context := context.set .rsp arguments.stack
    if arguments.has CLONE_SETTLS then
      match X86.Helpers.Null_Segment context.FS >>= X86.Helpers.Set_Segment_Base arguments.tls with
      | .error _ => throw (.gap "clone TLS segment")
      | .ok segment => context := { context with FS := segment }
    let childEntry : SyscallEntry := ⟨context⟩
    let childContext := childEntry.complete 0
    let fileId : FileTableId := if arguments.has CLONE_FILES then parent.fileTable else
      ⟨1 + (kernel.fileTables.toList.map (·.1.val)).foldl max 0⟩
    let fsId : FsContextId := if arguments.has CLONE_FS then parent.fsContext else
      ⟨1 + (kernel.fsContexts.toList.map (·.1.val)).foldl max 0⟩
    let owner ← getCurrent
    let (groupId, spaceId, kernel) := if fork then Id.run do
      let groupId := tid.toProcessId
      let spaceId : AddressSpaceId := ⟨1 + kernel.spaces.foldl (fun n id _ => max n id.val) 0⟩
      let (inherited, backing) := space.duplicate kernel.backing
      let group : Process := {
        parentThread := some owner
        signalActions := process.signalActions, limits := process.limits }
      return (groupId, spaceId, { kernel with
        backing
        processes := kernel.processes.insert groupId group
        spaces := kernel.spaces.insert spaceId inherited
        time.observations := kernel.time.observations.erase (.processCpu groupId) })
      else (parent.process, parent.space, kernel)
    let child : Task := Rseq.onFork (arguments.has CLONE_VM) parent { parent with
      process := groupId
      processCpuSample := if fork then none else (kernel.time.observations.get? (.processCpu groupId)).map TimeSpec.cpuNanoseconds
      threadOrder := if fork then 0 else kernel.nextThreadOrder groupId
      space := spaceId
      signalStack := if fork then parent.signalStack else {}
      pendingSignals := [], sharedSignalWake := false
      phase := if arguments.has CLONE_CHILD_SETTID && arguments.childTid != 0 then
          .starting childContext arguments.childTid
        else .parked childContext
      clearChildTid := if arguments.has CLONE_CHILD_CLEARTID then arguments.childTid else 0
      schedAttrs := parent.schedAttrs.onFork
      defaultTimerSlack := parent.timerSlack
      robustHead := 0
      fileTable := fileId
      fsContext := fsId }
    if fork then setKernel kernel
    if arguments.has CLONE_PARENT_SETTID then
      let _ ← growingStacks (writeUser32 arguments.parentTid (BitVec.ofNat 32 id))
    let settled := fun task : Task => { task with credentials.processLimitFlag := .clear }
    modify fun state => { state with kernel :=
      { (state.kernel.modifyTask owner settled).setTask tid child with
        fileTables := if arguments.has CLONE_FILES then state.kernel.fileTables else
          state.kernel.fileTables.insert fileId files.copy
        fsContexts := if arguments.has CLONE_FS then state.kernel.fsContexts else
          state.kernel.fsContexts.insert fsId fs
        time.observations := state.kernel.time.observations.erase (.threadCpu tid) } }
    return BitVec.ofNat 64 id

end LinuxUser.Syscalls.Clone
