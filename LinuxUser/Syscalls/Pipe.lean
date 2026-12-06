import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Iovec
import LinuxUser.Syscalls.Tkill
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Pipe

open Files

def number : BitVec 64 := 22
def pipe2Number : BitVec 64 := 293

def O_NOTIFICATION_PIPE : BitVec 32 := OpenFlags.O_EXCL

def resultSize : Nat := 8

inductive Allocation where
  | allocated
  | failed (error : Errno) (allowed : error = Errno.ENFILE ∨ error = Errno.ENOMEM)
  deriving DecidableEq

def Allocation.toAnswers : Allocation → List Answer
  | .allocated => []
  | .failed error _ => [.error error]

def Allocation.read : SysM Allocation := do
  match ← readLeadingError? fun error => error = Errno.ENFILE ∨ error = Errno.ENOMEM with
  | some ⟨error, allowed⟩ => return .failed error allowed
  | none => return .allocated

def create (fildes : BitVec 64) (flags : BitVec 32) : SysM (BitVec 64) := do
  if flags &&& ~~~(OpenFlags.O_CLOEXEC ||| OpenFlags.O_NONBLOCK ||| OpenFlags.O_DIRECT |||
      O_NOTIFICATION_PIPE) != 0 then
    return Errno.EINVAL.result
  if flags &&& OpenFlags.O_DIRECT != 0 then throw (.gap "pipe2 with O_DIRECT (packet mode)")
  if flags &&& O_NOTIFICATION_PIPE != 0 then throw (.gap "pipe2 with O_NOTIFICATION_PIPE")
  if let .failed error _ ← Allocation.read then return error.result
  let table ← getFileTable
  let limit := (← Files.resourceLimit RLIMIT_NOFILE).soft.toNat
  let ceiling := (← get).kernel.descriptorCeilingNat
  let closeOnExec := flags &&& OpenFlags.O_CLOEXEC != 0
  match ← Files.DescriptorReservationChoice.read table limit ceiling 0 with
  | .failed failure => return failure.error.toErrno.result
  | .reserved readEnd =>
    let taken := table.insert readEnd.descriptor
      { openFileId := (← get).kernel.freshOpenFile, closeOnExec }
    match ← Files.DescriptorReservationChoice.read taken limit ceiling 0 with
    | .failed failure => return failure.error.toErrno.result
    | .reserved writeEnd =>
      let result := littleEndianBytes readEnd.descriptor (resultSize / 2) ++
        littleEndianBytes writeEnd.descriptor (resultSize / 2)
      if !(← writeUserBytes fildes result) then return Errno.EFAULT.result
      let fileTable := (← getCurrentTask).fileTable
      let id := (← get).kernel.freshPipe
      let status := flags &&& OpenFlags.O_NONBLOCK
      for (descriptor, access) in
          [(readEnd.descriptor, OpenFlags.O_RDONLY), (writeEnd.descriptor, OpenFlags.O_WRONLY)] do
        modifyKernel (·.installOpenFile fileTable descriptor
          { target := .pipe id, offset := 0, status := access ||| status } closeOnExec)
      modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id {} }
      return 0

private def getPipe (file : OpenFileId) : SysM (OpenFile × PipeId) := do
  let some opened := (← get).kernel.openFiles.openFiles.get? file | throw .heldOpenFileMissing
  match opened.target.testPipe with
  | .is id => return (opened, id)
  | .isNot | .unknown =>
    throw (.invariant "the open description a blocked pipe call waits on is not a pipe")

private def pipeOf (id : PipeId) : SysM LinuxUser.Pipe := do
  let some pipe := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return pipe

private def setPipe (id : PipeId) (pipe : LinuxUser.Pipe) : SysM Unit :=
  modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id pipe }

private def nonBlockingWaitGap : Stop :=
  .gap "a blocked pipe read or write whose description has become non-blocking"

private def notifyReaders (id : PipeId) : SysM Unit :=
  modifyKernel (·.notifyPipeReaders id (Poll.readableMask.setWidth 32))

private def notifyWriters (id : PipeId) : SysM Unit :=
  modifyKernel (·.notifyPipeWriters id (Poll.writableMask.setWidth 32))

structure ReadChoice (available : Nat) where
  copied : Nat
  within : copied ≤ available
  deriving DecidableEq

def ReadChoice.toAnswers {available : Nat} (choice : ReadChoice available) : List Answer :=
  [.value choice.copied]

def ReadChoice.ofCount (available count : Nat) : SysM (ReadChoice available) := do
  if within : count ≤ available then return ⟨count, within⟩
  throw (.input .invalid)

def ReadChoice.read (available : Nat) : SysM (ReadChoice available) := do
  ofCount available (← readCount)

inductive WriteChoice (chunks : Nat) where
  | copied
  | faulted (index : Fin chunks) (segment : Nat)
  | outOfMemory (index : Fin chunks)
  deriving DecidableEq

def WriteChoice.toAnswers {chunks : Nat} : WriteChoice chunks → List Answer
  | .copied => []
  | .faulted index segment => [.value index.val, .error Errno.EFAULT, .value segment]
  | .outOfMemory index => [.value index.val, .error Errno.ENOMEM]

def WriteChoice.read (chunks : Nat) : SysM (WriteChoice chunks) := do
  let [.value index, .error error] ← peekAnswers 2 | return .copied
  discard readAnswer
  discard readAnswer
  if within : index < chunks then
    if error == Errno.ENOMEM then return .outOfMemory ⟨index, within⟩
    if error == Errno.EFAULT then
      let [.value segment] ← peekAnswers 1 | return .faulted ⟨index, within⟩ 0
      discard readAnswer
      return .faulted ⟨index, within⟩ segment
  throw (.input .invalid)

private def readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) (first : Bool) : SysM Outcome := do
  let pipe ← pipeOf id
  if pipe.isEmpty then
    if !(← get).kernel.pipeHasWriter id then return .returns 0
    if opened.hasFlag OpenFlags.O_NONBLOCK then throw nonBlockingWaitGap
    return ← block (match buffers with
      | [b] => .pipeRead file (BitVec.ofNat 64 b.address) count
      | _ => .pipeReadv file buffers count)
  let bytes := pipe.peek count
  let copied ← readCount
  discard <| scatterWithCount buffers bytes copied
  let { copied, .. } ← ReadChoice.ofCount bytes.length copied
  let consumed := pipe.consumedLength count copied
  let after := pipe.consume consumed
  setPipe id after
  if pipe.isFull && after.buffers.length < pipe.buffers.length then notifyWriters id
  if !first && !after.isEmpty then notifyReaders id
  return .returns (if consumed == 0 then Errno.EFAULT.result else BitVec.ofNat 64 consumed)

def resumeRead (file : OpenFileId) (buffers : List UserBuffer) (count : Nat) : SysM Outcome := do
  let (opened, id) ← getPipe file
  readPass file opened id buffers count false

private def readIterator (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) : SysM Outcome := do
  if count == 0 then return .returns 0
  let pipe ← pipeOf id
  if pipe.isEmpty && (← get).kernel.pipeHasWriter id && opened.hasFlag OpenFlags.O_NONBLOCK then
    return .returns Errno.EAGAIN.result
  readPass file opened id buffers count true

def read (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    SysM Outcome :=
  let size := min count.toNat maxRwCount
  readIterator file opened id [⟨buffer.toNat, size⟩] size

def interruptRead (file : OpenFileId) : SysM Outcome := do
  let (_, id) ← getPipe file
  let pipe ← pipeOf id
  if !(pipe.isEmpty && (← get).kernel.pipeHasWriter id) then throw (.input .invalid)
  return .returns Errno.ERESTARTSYS.result

private def writeResult (written : Nat) (error : Errno) : BitVec 64 :=
  if written == 0 then error.result else BitVec.ofNat 64 written

private def notifyAfterWrite (id : PipeId) (first : Bool) : SysM Unit := do
  notifyReaders id
  if !first && ((← get).kernel.pipe? id).any (!·.isFull) then notifyWriters id

private def writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : SysM Outcome := do
  let pipe ← pipeOf id
  let kernel := (← get).kernel
  if !kernel.pipeHasReader id then
    let sent ← Tkill.send (← getCurrent) (← getCurrentTask) Signal.SIGPIPE Signal.SI_USER
    notifyAfterWrite id first
    if sent matches .exits then return .exits
    return .returns (writeResult written Errno.EPIPE)
  let wasEmpty := pipe.isEmpty
  let chunks := pipe.writeChunks count first
  let merges := first && pipe.mergeLength count != 0
  let choice ← WriteChoice.read chunks.length
  let mut remaining := buffers
  let mut pipe := pipe
  let mut placed := 0
  let mut stopped : Option Errno := none
  for (size, index) in chunks.zipIdx do
    let merge := merges && index == 0
    if let .outOfMemory failing := choice then
      if failing.val == index then
        if merge || pipe.cachedPages != 0 then throw (.input .invalid)
        stopped := some Errno.ENOMEM
        break
    let faultSegment := match choice with
      | .faulted failing segment => if failing.val == index then some segment else none
      | .copied | .outOfMemory _ => none
    unless merge do pipe := { pipe with cachedPages := pipe.cachedPages - 1 }
    let some bytes ← readBuffers remaining size faultSegment | do
      if choice != .copied && faultSegment.isNone then throw (.input .invalid)
      unless merge do pipe := pipe.recyclePages 1
      stopped := some Errno.EFAULT
      break
    if !merge && pipe.externalReaders != 0 && opened.hasFlag OpenFlags.O_DIRECT then
      throw (.gap "a pipe write that queues a packet buffer (O_DIRECT)")
    pipe := if merge then pipe.merge bytes else pipe.push bytes
    remaining := advanceBuffers remaining size
    placed := placed + size
  setPipe id pipe
  let written := written + placed
  if let some error := stopped then
    notifyAfterWrite id first
    return .returns (writeResult written error)
  if placed == count then
    notifyAfterWrite id first
    return .returns (BitVec.ofNat 64 written)
  if opened.hasFlag OpenFlags.O_NONBLOCK then
    if first then
      notifyAfterWrite id true
      return .returns (writeResult written Errno.EAGAIN)
    throw nonBlockingWaitGap
  if placed != 0 && (← getCurrentTask).signalPending then
    notifyAfterWrite id first
    return .returns (BitVec.ofNat 64 written)
  if wasEmpty then notifyReaders id
  block (match remaining with
    | [b] => .pipeWrite file (BitVec.ofNat 64 b.address) (count - placed) written
    | _ => .pipeWritev file remaining (count - placed) written)

def resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    SysM Outcome := do
  let (opened, id) ← getPipe file
  writePass file opened id buffers count written false

def write (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    SysM Outcome := do
  let count := min count.toNat Files.maxRwCount
  if count == 0 then return .returns 0
  writePass file opened id [⟨buffer.toNat, count⟩] count 0 true

def vector (file : OpenFileId) (opened : OpenFile) (id : PipeId) (address : BitVec 64)
    (count : BitVec 32) (writing : Bool) : SysM Outcome := do
  match ← importUserIovecs address count.toNat with
  | .failed error => return .returns error.result
  | .empty => return .returns 0
  | .imported iter =>
    if writing then writePass file opened id iter.buffers iter.request 0 true
    else readIterator file opened id iter.buffers iter.request

def interruptWrite (file : OpenFileId) (written : Nat) : SysM Outcome := do
  let (_, id) ← getPipe file
  let pipe ← pipeOf id
  if !(pipe.isFull && (← get).kernel.pipeHasReader id) then throw (.input .invalid)
  notifyAfterWrite id false
  return .returns (writeResult written Errno.ERESTARTSYS)

def unmodeledExternalEvent : String := "a pipe-end holder's action outside the model"

def deliverExternal (id : PipeId) : SysM (BitVec 64) := do
  let some pipe := (← get).kernel.pipe? id | throw (.input .invalid)
  unless pipe.externalReaders != 0 do throw (.input .invalid)
  throw (.environment unmodeledExternalEvent)

end LinuxUser.Syscalls.Pipe
