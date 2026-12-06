import LinuxUser.Memory.UserCopy
import LinuxUser.Step

namespace LinuxUser.Rseq

def cpuIdStartOffset : BitVec 64 := 0
def cpuIdOffset : BitVec 64 := 4
def csOffset : BitVec 64 := 8
def nodeIdOffset : BitVec 64 := 20
def mmCidOffset : BitVec 64 := 24

def singleCpuMmCid : BitVec 32 := 0

def idFields (cpuIdStart cpuId nodeId mmCid : BitVec 32) : List (BitVec 64 × BitVec 32) :=
  [(cpuIdStartOffset, cpuIdStart), (cpuIdOffset, cpuId),
   (nodeIdOffset, nodeId), (mmCidOffset, mmCid)]

def registrationValid (registration : RseqRegistration) : Bool :=
  registration.valid

def clear (task : Task) : Task :=
  { task with rseq := none, rseqNotify := false }

def onFork (shareMemory : Bool) (parent child : Task) : Task :=
  if shareMemory then clear child
  else { child with rseq := parent.rseq, rseqNotify := parent.rseq.isSome }

def scheduleRefresh (task : Task) : Task :=
  { task with rseqNotify := task.rseq.isSome }

def scheduleRefreshFor (kernel : KernelData) (tid : Tid) : KernelData :=
  kernel.modifyTask tid scheduleRefresh

def areaChangeGapReason : String :=
  "a kernel change to a registered rseq area"

private structure AreaView where
  pages : List (Option AddressSpace.Mapping)
  bytes : Option (List UInt8)
  deriving DecidableEq

private def areaView (kernel : KernelData) (space : AddressSpaceId) (area : RseqRegistration) :
    Option AreaView := do
  let mapped ← kernel.space? space
  let address := area.address.toNat
  let size := RseqRegistration.abiSize
  let firstPage := address / BackingStore.pageSize
  let pageCount := BackingStore.pagesSpanned address size
  let pages := (List.range pageCount).map fun offset => mapped.mapping? (firstPage + offset)
  return { pages, bytes := mapped.readBytes kernel.backing address size }

def areasKept (before after : KernelData) : Bool :=
  after.tasks.toList.all fun (tid, task) =>
    match task.rseq, before.task? tid with
    | some area, some old =>
      old.rseq != some area || old.space != task.space ||
        areaView before old.space area == areaView after task.space area
    | _, _ => true

def guardTransition (before after : KernelData) (next : Unit → Step.Result) : Step.Result :=
  if areasKept before after then next ()
  else .gap (.feature areaChangeGapReason)

private def faultStop : Syscalls.Stop :=
  .gap "rseq return-to-user access would force SIGSEGV or require a kernel page fault"

private def writeIdFields (kernel : KernelData) (base : BitVec 64)
    (processor : Loader.LogicalCpu) : Except Syscalls.Stop KernelData :=
  (idFields processor.id processor.id processor.node singleCpuMmCid).foldlM
    (fun current (offset, value) => do
      let some next := current.copyToUser (base + offset).toNat (littleEndianBytes value.toNat 4)
        | throw faultStop
      return next) kernel

def refresh (kernel : KernelData) (tid : Tid) : Except Syscalls.Stop KernelData := do
  let some task := kernel.task? tid | return kernel
  let some registration := task.rseq |
    return if task.rseqNotify then kernel.modifyTask tid clear
      else kernel
  if kernel.current != some tid then
    throw (.invariant "rseq refresh ran for a task that is not current")
  if !registrationValid registration then
    throw (.invariant "registered rseq area violates alignment or user-range invariant")
  let some space := kernel.currentSpace? | throw .currentSpaceMissing
  let csAddress := (registration.address + csOffset).toNat
  let some cs := space.readBytes kernel.backing csAddress 8 | throw faultStop
  if littleEndian cs != 0 then
    throw (.gap "rseq critical section on return to user mode")
  let kernel ← writeIdFields kernel registration.address kernel.processor
  return kernel.modifyTask tid fun task => { task with rseqNotify := false }

def refreshIfNotified (kernel : KernelData) (tid : Tid) : Except Syscalls.Stop KernelData :=
  if kernel.current == some tid &&
      (kernel.task? tid).any (fun task => task.phase.isUser && task.rseqNotify) then
    refresh kernel tid
  else .ok kernel

def onUserReturn (tid : Tid) : Step.Result → Step.Result
  | .next next events =>
    match refreshIfNotified next.external tid with
    | .error stop => .ofStop .unsupportedForm stop
    | .ok external => .next { next with external } events
  | result => result

end LinuxUser.Rseq
