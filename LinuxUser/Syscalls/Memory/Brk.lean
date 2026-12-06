import LinuxUser.Syscalls.Memory.Operations
import LinuxUser.Driver.Memory

namespace LinuxUser.Syscalls.Memory.Brk

def number : BitVec 64 := 12

structure Arguments where
  address : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1⟩

private def dataRefusal (space : AddressSpace) (limits : ResourceLimits) (address : Nat) : Option Bool := do
  let heapBytes := address - space.programBreak.start
  let maximum := heapBytes + space.imageDataBytes.getD Range.taskSize
  if maximum == 0 then return false
  let limit ← (limits.limit RLIMIT_DATA).toOption
  if maximum ≤ limit.soft.toNat then return false
  if heapBytes + space.imageDataBytes.getD 0 > limit.soft.toNat then return true
  none

inductive Choice (refusalUnresolved crossesPages : Bool) where
  | admitted
  | dataLimit (unresolved : refusalUnresolved = true)
  | outOfMemory (crosses : crossesPages = true)
  deriving DecidableEq

def Choice.toAnswers {refusalUnresolved crossesPages : Bool} :
    Choice refusalUnresolved crossesPages → List Answer
  | .admitted => [.ok]
  | .dataLimit _ => [.error Errno.ENOSPC]
  | .outOfMemory _ => [.error Errno.ENOMEM]

def Choice.read (refusalUnresolved crossesPages : Bool) :
    SysM (Choice refusalUnresolved crossesPages) := do
  match ← readAnswer with
  | .ok => return .admitted
  | .error error =>
    if limited : error = Errno.ENOSPC ∧ refusalUnresolved = true then return .dataLimit limited.2
    if failed : error = Errno.ENOMEM ∧ crossesPages = true then return .outOfMemory failed.2
    throw (.input .invalid)
  | _ => throw (.input .invalid)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  let heap := space.programBreak
  let address := arguments.address.toNat
  let unchanged := BitVec.ofNat 64 heap.current
  if address == heap.current || address < heap.start || address > Range.taskSize then return unchanged
  let limits := (← getProcess).limits
  let refusal := dataRefusal space limits address
  if refusal == some true then return unchanged
  let oldPage := BackingStore.pageCount heap.current
  let newPage := BackingStore.pageCount address
  let pageSize := BackingStore.pageSize
  if newPage > oldPage then
    if oldPage * pageSize < kernel.capMmapFloor then return unchanged
    if !decide (space.Unmapped oldPage (newPage - oldPage + 1)) then return unchanged
    if (space.regions.getEntryGT? newPage).any (fun (first, next) =>
        next.growsDown && kernel.stackGuardGap.toOption.any (fun gap => (newPage + 1) * pageSize + gap > first * pageSize)) then
      return unchanged
    if ((limits.limit RLIMIT_AS).toOption).any (fun limit =>
        space.userPageCount + (newPage - oldPage) > limit.soft.toNat / pageSize) then return unchanged
  if newPage < oldPage && decide (space.Unmapped newPage (oldPage - newPage)) then return unchanged
  if newPage != oldPage || refusal.isNone then
    match ← Choice.read refusal.isNone (newPage != oldPage) with
    | .admitted => pure ()
    | .dataLimit _ => return unchanged
    | .outOfMemory _ =>
      if newPage < oldPage then
        modifyKernel fun k => k.modifySpace task.space (·.splitRange newPage (oldPage - newPage))
      return unchanged
  if newPage < oldPage then
    if kernel.driverProtects task.space (newPage * pageSize) ((oldPage - newPage) * pageSize) then
      throw (.gap "brk shrink over a KVM APIC-access page")
    modifyKernel fun k => k.unmapPages task.space newPage (oldPage - newPage)
  else if newPage > oldPage then
    modifyKernel fun k => k.mapFreshPages task.space oldPage (newPage - oldPage) ⟨true, true, false⟩
  modifyKernel fun k => k.modifySpace task.space fun space =>
    { space with programBreak := { heap with current := address } }
  return arguments.address

end LinuxUser.Syscalls.Memory.Brk
