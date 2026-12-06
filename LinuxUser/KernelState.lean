import LinuxUser.Recorded
import LinuxUser.Task
import LinuxUser.Process
import LinuxUser.Time
import LinuxUser.FileTable
import LinuxUser.FileSystem.FsContext
import LinuxUser.Driver.State
import LinuxUser.Socket.Valid
import LinuxUser.Loader.Layout
import LinuxUser.Memory.AddressSpace

namespace LinuxUser

open Std

inductive MemfdNoexecScope where
  | exec
  | noexecSeal
  | noexecEnforced
  deriving DecidableEq, BEq, Inhabited

inductive OvercommitMode where
  | heuristic
  | always
  | never
  deriving DecidableEq, BEq, Inhabited

def OvercommitMode.pageChargeSucceeds : OvercommitMode → Bool
  | .heuristic | .always => true
  | .never => false

def OvercommitMode.ofSetting? : Nat → Option OvercommitMode
  | 0 => some .heuristic
  | 1 => some .always
  | 2 => some .never
  | _ => none

inductive BpfJitHardening where
  | off
  | unprivileged
  | all
  deriving DecidableEq, BEq, Inhabited

def BpfJitHardening.ofSetting? : Nat → Option BpfJitHardening
  | 0 => some .off
  | 1 => some .unprivileged
  | 2 => some .all
  | _ => none

inductive KernelData.Settings where
  | captured (overcommit : Recorded OvercommitMode := .unknown)
      (mmapMinAddr stackGuardGap : Recorded Nat := .unknown)
  | launch (configuration : Loader.Configuration)
  deriving Inhabited

def KernelData.Settings.configuration : KernelData.Settings → Recorded Loader.Configuration
  | .launch configuration => .known configuration
  | .captured .. => .unknown

structure KernelData.HostFacts where
  settings : KernelData.Settings := .captured
  kvm : Recorded Kvm.HostConfig := .unknown
  nsmMinor : Option Nat := none
  bpfJitEnable : Recorded Bool := .unknown
  bpfJitHarden : Recorded BpfJitHardening := .unknown
  descriptorCeiling : Recorded (BitVec 64) := .unknown
  fileIdentitiesMapped : Recorded Bool := .unknown
  uidMap : Recorded IdMap := .unknown
  gidMap : Recorded IdMap := .unknown
  nestedPidNamespace : Recorded Bool := .unknown
  memfdNoexec : Recorded MemfdNoexecScope := .unknown
  deriving Inhabited

inductive PendingExec where
  | install (file : FileId) (executable : Loader.Executable) (input : Loader.Input)
      (choice : Loader.Choice) (layout : Loader.Layout) (stackLimit : ResourceLimit)
      (interpreter : Option Loader.Interpreter)
  | killed (file : FileId) (interpreterFile : Option FileId)

def PendingExec.files : PendingExec → List FileId
  | .install file _ _ _ _ _ interpreter => file :: (interpreter.map (·.file)).toList
  | .killed file interpreterFile => file :: interpreterFile.toList

structure KernelData where
  tasks : TreeMap Tid Task compare := {}
  processes : TreeMap ProcessId Process compare := {}
  spaces : TreeMap AddressSpaceId AddressSpace compare := {}
  fileTables : TreeMap FileTableId FileTable compare := {}
  fsContexts : TreeMap FsContextId FsContext compare := {}
  backing : BackingStore := {}
  current : Option Tid := none
  processor : Loader.LogicalCpu := {}
  namespaceReaper : Tid := ProcessId.namespaceInit.leaderTid
  notifyingChild : Option ProcessId := none
  pendingExecs : TreeMap Tid PendingExec compare := {}
  hostFacts : KernelData.HostFacts := {}
  fileSystem : FileSystem := .empty
  openFiles : OpenFileTable := .empty
  ttys : TreeMap TtyId Tty compare := {}
  pipes : TreeMap PipeId Pipe compare := {}
  sockets : SocketTable := .empty
  drivers : Driver.State := {}
  overflowIds : Recorded (UserId × GroupId) := .unknown
  randomReady : Bool := false
  time : TimeState := {}
  deriving Inhabited

abbrev KernelState := X86.State KernelData

namespace KernelData

def overcommit (s : KernelData) : Recorded OvercommitMode :=
  match s.hostFacts.settings with
  | .launch c => .ofOption (OvercommitMode.ofSetting? c.host.overcommit)
  | .captured mode _ _ => mode

def dacMmapMinAddr (s : KernelData) : Recorded Nat :=
  match s.hostFacts.settings with
  | .launch c => .known c.dacMmapMinAddr
  | .captured .. => .unknown

def mmapMinAddr (s : KernelData) : Recorded Nat :=
  match s.hostFacts.settings with
  | .launch c => .ofOption (c.host.lsmMmapMinAddr.map (max c.dacMmapMinAddr))
  | .captured _ minimum _ => minimum

def mmapMinAddrAtLeast (s : KernelData) : Nat :=
  s.mmapMinAddr.toOption.getD (s.dacMmapMinAddr.toOption.getD 0)

def placementFloor (s : KernelData) : Nat := max BackingStore.pageSize s.mmapMinAddrAtLeast

def bpfJitBlindingEnabled (kernel : KernelData) (credentials : Credentials) : Option Bool :=
  match kernel.hostFacts.bpfJitEnable.toOption, kernel.hostFacts.bpfJitHarden.toOption with
  | some false, _ | _, some .off => some false
  | some true, some .unprivileged => some !credentials.capabilities.bpfCapable
  | some true, some .all => some true
  | _, _ => none

def stackGuardGap (s : KernelData) : Recorded Nat :=
  match s.hostFacts.settings with
  | .launch c => .known c.stackGuardGap
  | .captured _ _ gap => gap

def pageSize : Nat := BackingStore.pageSize

def task? (s : KernelData) (t : Tid) : Option Task := s.tasks.get? t
def setTask (s : KernelData) (t : Tid) (task : Task) : KernelData :=
  { s with tasks := s.tasks.insert t task }
def modifyTask (s : KernelData) (t : Tid) (f : Task → Task) : KernelData :=
  { s with tasks := s.tasks.modify t f }

def process? (s : KernelData) (id : ProcessId) : Option Process := s.processes.get? id
def space? (s : KernelData) (id : AddressSpaceId) : Option AddressSpace := s.spaces.get? id
def fileTable? (s : KernelData) (id : FileTableId) : Option FileTable := s.fileTables.get? id
def fsContext? (s : KernelData) (id : FsContextId) : Option FsContext := s.fsContexts.get? id
def tty? (s : KernelData) (id : TtyId) : Option Tty := s.ttys.get? id
def ttyRole? (s : KernelData) (id : TtyId) : Option Tty.Role := (s.tty? id).map Tty.role
def pipe? (s : KernelData) (id : PipeId) : Option Pipe := s.pipes.get? id

def openFileHeldByDescriptorOrWait (s : KernelData) (file : OpenFileId) : Bool :=
  s.fileTables.toList.any (fun (_, table) =>
    table.descriptors.toList.any fun (_, entry) => entry.openFileId == file) ||
  s.tasks.toList.any (fun (_, task) => task.heldWait.any (·.references.contains file))

def signalGroup? (s : KernelData) (tid : Tid) : Option ProcessId :=
  (s.task? tid).map Task.process <|> (if s.processes.contains tid.toProcessId then some tid.toProcessId else none)

def externalPid (s : KernelData) (id : Nat) : Bool :=
  id == 1 || s.processes.toList.any fun (_, p) =>
    p.parentThread.isNone && match p.externalParent with
      | some (.pid pid) => pid != 0 && pid.toNat == id
      | _ => false

def pidInUse (s : KernelData) (tid : Tid) : Bool :=
  (s.signalGroup? tid).isSome || s.externalPid tid.val

def socket? (s : KernelData) (id : SocketId) : Option Socket := s.sockets.socket? id

def modifySocket (s : KernelData) (id : SocketId) (f : Socket → Socket) : KernelData :=
  { s with sockets := s.sockets.modify id f }

def currentTask? (s : KernelData) : Option Task := s.current.bind s.task?
def currentProcess? (s : KernelData) : Option Process := s.currentTask?.bind (s.process? ·.process)
def currentSpace? (s : KernelData) : Option AddressSpace := s.currentTask?.bind (s.space? ·.space)
def currentFileTable? (s : KernelData) : Option FileTable := s.currentTask?.bind (s.fileTable? ·.fileTable)
def currentFsContext? (s : KernelData) : Option FsContext := s.currentTask?.bind (s.fsContext? ·.fsContext)

def capMmapFloor (s : KernelData) : Nat :=
  if s.currentTask?.any (·.credentials.capabilities.sysRawio) then 0 else s.dacMmapMinAddr.toOption.getD 0

def limits? (s : KernelData) (task : Task) : Option ResourceLimits := (s.process? task.process).map (·.limits)

def modifySpace (s : KernelData) (id : AddressSpaceId) (f : AddressSpace → AddressSpace) : KernelData :=
  { s with spaces := s.spaces.modify id f }

def modifyProcess (s : KernelData) (id : ProcessId) (f : Process → Process) : KernelData :=
  { s with processes := s.processes.modify id f }

def nextThreadOrder (s : KernelData) (process : ProcessId) : Nat :=
  s.tasks.foldl (fun order _ t =>
    if t.process == process then max order (t.threadOrder + 1) else order) 0

def threadsInOrder (s : KernelData) (process : ProcessId) : List (Tid × Task) :=
  (s.tasks.toList.filter fun (_, t) => t.process == process).mergeSort
    fun a b => a.2.threadOrder ≤ b.2.threadOrder

def parentProcess? (s : KernelData) (child : Process) : Option ProcessId :=
  (child.parentThread.bind s.task?).map Task.process

def childrenOf (s : KernelData) (owner : Tid) : List ProcessId :=
  s.processes.toList.filterMap fun (pid, child) => if child.parentThread == some owner then some pid else none

def aliveThread? (s : KernelData) (pid : ProcessId) : Option Tid :=
  ((s.threadsInOrder pid).find? (!·.2.pfExiting)).map (·.1)

def ancestors (s : KernelData) (pid : ProcessId) : List ProcessId := Id.run do
  let mut result : List ProcessId := []
  let mut current := pid
  for _ in [:s.processes.size] do
    let some parent := (s.process? current).bind s.parentProcess? | break
    if parent == pid || result.contains parent then break
    result := result ++ [parent]
    current := parent
  return result

def reparentChildren (s : KernelData) (children : List ProcessId) (parent : Option Tid)
    (external : ExternalParent := .unknown) : KernelData :=
  children.foldl (fun k pid => k.modifyProcess pid fun child =>
    { child with parentThread := parent, externalParent := if parent.isSome then none else some external }) s

def modifyFileTable (s : KernelData) (id : FileTableId) (f : FileTable → FileTable) : KernelData :=
  { s with fileTables := s.fileTables.modify id f }

def modifyFsContext (s : KernelData) (id : FsContextId) (f : FsContext → FsContext) : KernelData :=
  { s with fsContexts := s.fsContexts.modify id f }

def modifyTty (s : KernelData) (id : TtyId) (f : Tty → Tty) : KernelData :=
  { s with ttys := s.ttys.modify id f }

def pipeHasReader (s : KernelData) (id : PipeId) : Bool :=
  (s.openFiles.openFiles.toList.any fun (_, openFile) => match openFile.target.testPipe with
    | .is pipe => pipe == id && decide openFile.Readable
    | .isNot | .unknown => false) ||
  (s.pipe? id).any (·.externalReaders != 0)

def pipeHasWriter (s : KernelData) (id : PipeId) : Bool :=
  s.openFiles.openFiles.toList.any fun (_, openFile) => match openFile.target.testPipe with
    | .is pipe => pipe == id && decide openFile.Writable
    | .isNot | .unknown => false

def freshPipe (s : KernelData) : PipeId :=
  match s.pipes.maxKey? with
  | some highest => highest + 1
  | none => 0

def descriptorCeilingNat (s : KernelData) : Option Nat :=
  s.hostFacts.descriptorCeiling.toOption.map (·.toNat)

def fileTableShared (s : KernelData) (caller : Tid) (table : FileTableId) : Bool :=
  s.tasks.toList.any fun (tid, task) => tid != caller && task.holdsResources && task.fileTable == table

private def nextUnused (used : Std.HashSet Nat) (start : Nat) : Nat :=
  go used.size start
where
  go : Nat → Nat → Nat
    | 0, id => id
    | fuel + 1, id => if used.contains id then go fuel (id + 1) else id

def fileIdsInUse (s : KernelData) : Std.HashSet FileId :=
  let used := s.fileSystem.fileIdsInUse
  let used := s.fsContexts.foldl (init := used) fun used _ context =>
    used.insert context.currentDirectory
  let used := s.openFiles.openFiles.foldl (init := used) fun used _ openFile =>
    match openFile.target with
    | .file id => used.insert id
    | .driver driverFile => driverFile.node?.elim used used.insert
    | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .external => used
  let used := s.spaces.foldl (init := used) fun used _ space =>
    let used := space.executable.elim used used.insert
    let used := space.interpreter.elim used used.insert
    space.regions.foldl (init := used) fun used _ region =>
      match region.kind with
      | .privateFile page | .sharedFile page _ => used.insert page.file
      | .privateAnonymous | .sharedAnonymous | .elfImage | .other => used
  s.pendingExecs.foldl (init := used) fun used _ work => work.files.foldl (·.insert ·) used

def fileIdInUse (s : KernelData) (file : FileId) : Bool :=
  s.fileIdsInUse.contains file

def freshFile (s : KernelData) : FileId :=
  nextUnused s.fileIdsInUse s.fileSystem.nextFile

private def insertWaitOpenFileIds (used : Std.HashSet OpenFileId) (wait : Wait) :
    Std.HashSet OpenFileId :=
  wait.openFileIdsInUse.foldl (·.insert ·) used

def openFileIdsInUse (s : KernelData) : Std.HashSet OpenFileId :=
  let used := s.openFiles.openFiles.foldl (init := {}) fun used id openFile =>
    let used := used.insert id
    match openFile.target with
    | .epoll state =>
      let used := state.interests.foldl (fun used interest => used.insert interest.key.file) used
      let used := state.pending.foldl (fun used key => used.insert key.file) used
      state.scan.elim used fun scan =>
        let used := scan.candidates.foldl (fun used key => used.insert key.file) used
        scan.deferred.foldl (fun used key => used.insert key.file) used
    | .file _ | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .socket _ | .driver _ | .external => used
  let used := s.fileTables.foldl (init := used) fun used _ table =>
    table.descriptors.foldl (init := used) fun used _ entry => used.insert entry.openFileId
  let used := s.tasks.foldl (init := used) fun used _ task =>
    let used := match task.phase with
      | .blocked _ wait => insertWaitOpenFileIds used wait
      | .exiting work => work.wait.elim used (insertWaitOpenFileIds used)
      | .user | .parked _ | .syscall _ | .interrupted _ _ | .trapped _ | .starting _ _ | .exec =>
        used
    task.restartBlock.elim used (insertWaitOpenFileIds used)
  s.drivers.insertOpenFileIds used

def openFileIdInUse (s : KernelData) (id : OpenFileId) : Bool :=
  s.openFileIdsInUse.contains id

def freshOpenFile (s : KernelData) : OpenFileId :=
  nextUnused s.openFileIdsInUse s.openFiles.nextOpenFile

def installOpenFile (s : KernelData) (table : FileTableId) (descriptor : DescriptorNumber)
    (openFile : OpenFile) (closeOnExec : Bool) : KernelData :=
  let openFileId := s.freshOpenFile
  let s := s.modifyFileTable table (·.insert descriptor { openFileId, closeOnExec })
  { s with openFiles := { s.openFiles with
      openFiles := s.openFiles.openFiles.insert openFileId openFile
      nextOpenFile := openFileId + 1 } }

def notifyReady (s : KernelData) (file : OpenFileId) (events : BitVec 32) : KernelData :=
  { s with openFiles := s.openFiles.mapEpolls (·.notify (· == file) events) }

def notifyTty (s : KernelData) (tty : TtyId) (events : BitVec 32) : KernelData :=
  let woken file := (s.openFiles.openFiles.get? file).any fun openFile =>
    match openFile.target.testTty with
    | .is id => id == tty
    | .isNot | .unknown => false
  { s with openFiles := s.openFiles.mapEpolls (·.notify woken events) }

def notifyPipeReaders (s : KernelData) (id : PipeId) (events : BitVec 32) : KernelData :=
  let woken file := (s.openFiles.openFiles.get? file).any fun openFile =>
    match openFile.target.testPipe with
    | .is pipe => pipe == id && decide openFile.Readable
    | .isNot | .unknown => false
  { s with openFiles := s.openFiles.mapEpolls (·.notify woken events) }

def notifyPipeWriters (s : KernelData) (id : PipeId) (events : BitVec 32) : KernelData :=
  let woken file := (s.openFiles.openFiles.get? file).any fun openFile =>
    match openFile.target.testPipe with
    | .is pipe => pipe == id && decide openFile.Writable
    | .isNot | .unknown => false
  { s with openFiles := s.openFiles.mapEpolls (·.notify woken events) }

def receiveTtyInput (s : KernelData) (tty : TtyId) (items : List Tty.Input) : KernelData :=
  let canonical := (s.tty? tty).all (·.canonical)
  let s := s.modifyTty tty (·.receiveInput items)
  let wakes := if canonical then items.any Tty.Input.isLineBoundary
    else (s.tty? tty).any (!·.remainingInput.isEmpty)
  if wakes then s.notifyTty tty (Poll.readableMask.setWidth 32) else s

def receiveTtyEndOfFile (s : KernelData) (tty : TtyId) : KernelData :=
  (s.modifyTty tty (·.receiveEndOfFile)).notifyTty tty (Poll.readableMask.setWidth 32)

def mappingAt? (s : KernelData) (id : AddressSpaceId) (addr : Nat) : Option AddressSpace.Mapping :=
  (s.space? id).bind (·.mappingAt? addr)

def mappingAgrees (s : KernelData) (mapping : AddressSpace.Mapping) : Bool :=
  match mapping.kind with
  | .privateFile page =>
    match s.fileSystem.contents.get? page.file with
    | some (.known size pages) =>
      if page.index < BackingStore.pageCount size then
        match mapping.fileState with
        | .file => (pages.get? page.index).isSome && pages.get? page.index == mapping.backing
        | .copy => mapping.backing.isSome
      else mapping.backing.isNone && mapping.fileState == .file
    | some (.unknown _) => mapping.fileState == .copy && mapping.backing.isSome
    | none => false
  | .sharedFile page _ =>
    match s.fileSystem.contents.get? page.file with
    | some (.known size pages) =>
      if page.index < BackingStore.pageCount size then
        (pages.get? page.index).isSome && pages.get? page.index == mapping.backing
      else mapping.backing.isNone
    | some (.unknown _) | none => false
  | _ => mapping.backing.isSome

def onlyThread (s : KernelData) (t : Tid) (process : ProcessId) : Bool :=
  s.tasks.toList.all fun (other, task) => other == t || task.process != process

def hasOtherTask (s : KernelData) (t : Tid) : Bool :=
  s.tasks.toList.any fun (other, _) => other != t

def onlyLiveThread (s : KernelData) (t : Tid) (process : ProcessId) : Bool :=
  s.tasks.toList.all fun (other, task) => other == t || task.process != process || task.exitWork.isSome

def unkillable (s : KernelData) (pid : ProcessId) : Bool :=
  pid == .namespaceInit && !(s.process? pid).any fun p => p.unkillableCleared || p.groupExit.isSome

def clearUnkillable (s : KernelData) (pid : ProcessId) : KernelData :=
  if pid == .namespaceInit then s.modifyProcess pid ({ · with unkillableCleared := true }) else s

def driverFileValid (s : KernelData) (file : DriverFile) : Bool :=
  file.node?.all (fun node => (s.fileSystem.metadata.get? node).any fun metadata =>
    (metadata.kind.specialDevice?.bind (Driver.registered? s.hostFacts.nsmMinor)) == some file.driver) &&
    s.drivers.holds file

def blockedWaitValid (s : KernelData) (wait : Wait) : Bool :=
  let hasPipe (file : OpenFileId) := (s.openFiles.openFiles.get? file).any fun opened =>
    opened.target.testPipe matches .is _
  match wait with
  | .eventfdRead file _ | .eventfdWrite file _ =>
    (s.openFiles.openFiles.get? file).any fun openFile => match openFile.target.testEventfd with
      | .is _ => true
      | .isNot | .unknown => false
  | .timerfdRead file _ =>
    (s.openFiles.openFiles.get? file).any fun openFile => match openFile.target.testTimerfd with
      | .is _ => true
      | .isNot | .unknown => false
  | .pipeRead file .. | .pipeWrite file .. => hasPipe file
  | .pipeReadv file buffers count | .pipeWritev file buffers count _ =>
    hasPipe file && count > 0 && count == (buffers.map (·.length)).sum &&
      buffers.all (fun b => AddressSpace.isUserRange b.address b.length)
  | .driver wait => wait.valid s.openFiles
  | .socket wait => wait.valid s.sockets s.openFiles
  | .futex _ | .poll _ | .epoll _ | .pause | .child .. | .sleep _ | .mremap .. => true

def valid (s : KernelData) : Bool :=
  s.sockets.valid && s.sockets.consistentWith s.openFiles &&
  s.current.all (s.tasks.contains ·) &&
    s.currentTask?.all (fun task => !(task.phase matches .blocked _ _)) &&
    s.current.all (fun tid => (s.task? tid).all fun task =>
      task.phase != .exec || s.onlyThread tid task.process) &&
    (s.process? .namespaceInit).all (fun p => p.groupExit.isSome ||
      (s.task? s.namespaceReaper).any (·.process == .namespaceInit)) &&
    s.notifyingChild.all (fun pid => s.current.isNone && (s.process? pid).any
      (fun p => p.exitStatus.isSome && p.parentThread.isSome && p.exitedLeader.isSome)) &&
    s.pendingExecs.toList.all (fun (tid, work) => work.files.all s.fileSystem.metadata.contains &&
      (s.task? tid).any (fun t => t.phase == .exec)) &&
    s.tasks.toList.all (fun (tid, task) =>
      (0 < tid.val && tid.val < pidMaxLimit) &&
      (s.process? task.process).any (·.exitStatus.isNone) &&
      (!task.holdsResources || (s.spaces.contains task.space && s.fileTables.contains task.fileTable &&
        s.fsContexts.contains task.fsContext)) &&
      (task.phase != .exec || s.pendingExecs.contains tid) &&
      task.rseq.all RseqRegistration.valid &&
      (!task.rseqNotify || task.rseq.isSome) &&
      (match task.phase with
       | .blocked _ wait => s.blockedWaitValid wait
       | _ => true)) &&
    s.processes.toList.all (fun (pid, process) =>
      (0 < pid.val && pid.val < pidMaxLimit) &&
      (match s.task? pid.leaderTid with
       | some leader => leader.process == pid && process.exitedLeader.isNone
       | none => process.exitedLeader.isSome) &&
      (process.exitStatus.isSome || s.tasks.toList.any fun (_, t) => t.process == pid) &&
      process.parentThread.all (fun owner => (s.task? owner).any (·.process != pid))) &&
    s.spaces.toList.all (fun (_, space) =>
      space.valid && space.executable.all s.fileSystem.metadata.contains &&
      space.interpreter.all s.fileSystem.metadata.contains &&
      space.mappings.toList.all (fun (_, mapping) =>
        mapping.backing.all s.backing.allocated && s.mappingAgrees mapping)) &&
    s.fileTables.toList.all (fun (_, table) =>
      table.descriptors.toList.all fun (_, entry) =>
        s.openFiles.openFiles.contains entry.openFileId) &&
    s.openFiles.openFiles.toList.all (fun (_, openFile) => match openFile.target with
      | .tty id => s.ttys.contains id
      | .file id => (s.fileSystem.metadata.get? id).any fun metadata =>
        metadata.kind.specialDevice?.isNone || openFile.hasFlag Syscalls.Files.OpenFlags.O_PATH
      | .driver driverFile =>
        !openFile.hasFlag Syscalls.Files.OpenFlags.O_PATH && s.driverFileValid driverFile
      | .pipe id => s.pipes.contains id
      | .socket id =>
        !openFile.hasFlag Syscalls.Files.OpenFlags.O_PATH &&
          openFile.status &&& Syscalls.Files.OpenFlags.O_ACCMODE == Syscalls.Files.OpenFlags.O_RDWR &&
          s.sockets.sockets.contains id
      | .eventfd _ | .timerfd _ | .epoll _ | .external => true) &&
    s.drivers.valid s.spaces &&
    s.ttys.toList.all (fun (_, tty) => tty.valid) &&
    (let pipeCounts := s.openFiles.pipeDescriptionCounts
     s.pipes.toList.all (fun (id, pipe) =>
       pipe.valid && pipe.externalReaders + pipeCounts.getD id 0 < Pipe.openDescriptionLimit)) &&
    (s.fileSystem.pages.all s.backing.allocated && s.fileSystem.deviceNumbersValid)

def othersMayExceedProcessLimit (s : KernelData) (caller : Tid) (process : Process) (uid : UserId) : Bool :=
  let tasks := s.tasks.foldl (fun n tid task =>
    if tid != caller && task.credentials.uid == uid then n + 1 else n) 0
  let count := s.processes.foldl (fun n _ process =>
    if process.exitedLeader.any (·.credentials.uid == uid) then n + 1 else n) tasks
  count != 0 && (process.limits.limit RLIMIT_NPROC).toOption.all (·.soft.toNat < count)

def fileInUseForExec (s : KernelData) (file : FileId) : Bool :=
  s.pendingExecs.toList.any (fun (_, work) => work.files.contains file) ||
    s.spaces.toList.any fun (_, space) => space.executable == some file

def interpreterMapped (s : KernelData) (file : FileId) : Bool :=
  s.spaces.toList.any fun (_, space) => space.interpreter == some file

def fileLive (s : KernelData) (file : FileId) : Bool :=
  (s.fileSystem.metadata.get? file).any (0 < ·.linkCount) || s.fileInUseForExec file ||
    s.interpreterMapped file ||
    s.openFiles.openFiles.toList.any (fun (_, openFile) => match openFile.target with
      | .file id => id == file
      | .driver driverFile => driverFile.node? == some file
      | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .external => false) ||
    s.spaces.toList.any (fun (_, space) => space.mappings.toList.any fun (_, mapping) =>
      mapping.kind.filePage?.any (·.file == file)) ||
    s.fsContexts.toList.any fun (_, context) => context.currentDirectory == file

def inodeInUse (s : KernelData) (device inode : Nat) : Bool :=
  s.fileSystem.metadata.toList.any fun (file, metadata) =>
    metadata.deviceInodeKnown && metadata.device == device && metadata.inode == inode &&
      s.fileLive file

def FreshInode (s : KernelData) (device inode : Nat) : Prop :=
  inode < 2 ^ 64 ∧ s.inodeInUse device inode = false

instance (s : KernelData) (device inode : Nat) : Decidable (s.FreshInode device inode) := by
  unfold FreshInode
  infer_instance

def allocate (s : KernelData) (n : Nat) : BackingStore.PageId × KernelData :=
  let (first, backing) := s.backing.allocate n
  (first, { s with backing })

def allocateZeroed (s : KernelData) (count : Nat) : BackingStore.PageId × KernelData :=
  let (first, allocated) := s.allocate count
  (first, { allocated with backing := allocated.backing.clearPages first count })

def mapFreshPages (s : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind := .privateAnonymous)
    (growsDown : Bool := false) : KernelData :=
  let (first, allocated) := s.allocateZeroed count
  allocated.modifySpace id fun space => space.mapPages start first count permissions kind growsDown

def mapPages (s : KernelData) (id : AddressSpaceId) (start backingStart count : Nat)
    (permissions : AddressSpace.Permissions) : Option KernelData := do
  let _ ← s.space? id
  guard (count = 0 ∨ backingStart + count ≤ s.backing.nextPage)
  return s.modifySpace id (·.mapPages start backingStart count permissions)

def unmapPages (s : KernelData) (id : AddressSpaceId) (start count : Nat) : KernelData :=
  s.modifySpace id (·.unmapPages start count)

def readPrefix (s : KernelData) (id : AddressSpaceId) (access : AddressSpace.Access)
    (address length : Nat) : Option AddressSpace.ReadPrefixResult := do
  let space ← s.space? id
  return space.readPrefix s.backing access address length

def writeByte (s : KernelData) (id : AddressSpaceId) (address : Nat) (byte : UInt8) :
    Option KernelData := do
  let space ← s.space? id
  return { s with backing := space.writeByte s.backing address byte }

structure WritePrefixResult where
  kernel : KernelData
  written : Nat
  firstFault : Option Nat

def writePrefix (s : KernelData) (id : AddressSpaceId) (address : Nat) (bytes : List UInt8) :
    Option WritePrefixResult := do
  let space ← s.space? id
  let rec copy (state : KernelData) (address : Nat) : List UInt8 → WritePrefixResult
    | [] => ⟨state, 0, none⟩
    | byte :: bytes =>
      if !AddressSpace.isUserAddress address then ⟨state, 0, some address⟩ else
      match space.resolve address with
      | some (mapping, _, _) =>
        if mapping.pagePermissions.allows .write then
          let changed := { state with backing := space.writeByte state.backing address byte }
          let after := copy changed (address + 1) bytes
          ⟨after.kernel, after.written + 1, after.firstFault⟩
        else ⟨state, 0, some address⟩
      | none => ⟨state, 0, some address⟩
  return copy s address bytes

structure TaskAt (s : KernelData) (tid : Tid) : Type where
  present : (s.task? tid).isSome = true

namespace TaskAt

variable {s : KernelData} {tid : Tid}

def task (ref : TaskAt s tid) : Task := (s.task? tid).get ref.present

end TaskAt

def taskAt? (s : KernelData) (tid : Tid) : Option (TaskAt s tid) :=
  if present : (s.task? tid).isSome = true then some ⟨present⟩ else none

structure UserExecution (s : KernelData) (tid : Tid) : Type extends TaskAt s tid where
  selected : s.current = some tid
  user : toTaskAt.task.phase.isUser = true
  spacePresent : (s.space? toTaskAt.task.space).isSome = true

namespace UserExecution

variable {s : KernelData} {tid : Tid}

def task (ref : UserExecution s tid) : Task := ref.toTaskAt.task

def space (ref : UserExecution s tid) : AddressSpace :=
  (s.space? ref.task.space).get ref.spacePresent

end UserExecution

def userExecution? (s : KernelData) (tid : Tid) : Option (UserExecution s tid) := do
  let ref ← s.taskAt? tid
  if selected : s.current = some tid then
    if user : ref.task.phase.isUser = true then
      if spacePresent : (s.space? ref.task.space).isSome = true then
        return { toTaskAt := ref, selected, user, spacePresent }
      else none
    else none
  else none

structure PendingSyscall (s : KernelData) (tid : Tid) : Type extends TaskAt s tid where
  selected : s.current = some tid
  pending : toTaskAt.task.phase.syscallEntry?.isSome = true

namespace PendingSyscall

variable {s : KernelData} {tid : Tid}

def task (ref : PendingSyscall s tid) : Task := ref.toTaskAt.task

def entry (ref : PendingSyscall s tid) : SyscallEntry :=
  ref.task.phase.syscallEntry?.get ref.pending

end PendingSyscall

def pendingSyscall? (s : KernelData) (tid : Tid) : Option (PendingSyscall s tid) := do
  let ref ← s.taskAt? tid
  if selected : s.current = some tid then
    if pending : ref.task.phase.syscallEntry?.isSome = true then
      return { toTaskAt := ref, selected, pending }
    else none
  else none

end KernelData

end LinuxUser
