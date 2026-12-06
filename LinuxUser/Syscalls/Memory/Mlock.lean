import LinuxUser.Syscalls.Memory.Operations
import LinuxUser.Driver.Memory

namespace LinuxUser.Syscalls.Memory.Mlock

def number : BitVec 64 := 149

structure Arguments where
  address : BitVec 64
  length : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2⟩

def Arguments.firstPage (arguments : Arguments) : Nat :=
  arguments.address.toNat / BackingStore.pageSize

def Arguments.pages (arguments : Arguments) : Nat :=
  (arguments.length.toNat + arguments.address.toNat % BackingStore.pageSize +
    (BackingStore.pageSize - 1)) % 2 ^ 64 / BackingStore.pageSize

def Arguments.wraps (arguments : Arguments) : Bool :=
  arguments.pages != 0 &&
    (arguments.firstPage + arguments.pages) * BackingStore.pageSize ≥ 2 ^ 64

def walked (space : AddressSpace) (arguments : Arguments) : Nat :=
  mappedPrefix space arguments.firstPage arguments.pages

def fixupFailure? (space : AddressSpace) (arguments : Arguments) (locked : Bool) (pages : Nat) :
    Option AddressSpace := do
  let first := arguments.firstPage
  let current := first + pages
  guard (pages < walked space arguments)
  let (start, region) ← space.region? current
  guard (region.locked != locked && (pages == 0 || current == start))
  let cutsStart := pages == 0 && first != 0 && withinOneVma? space (first - 1) 2 != some false
  let cutsEnd := withinOneVma? space current (arguments.pages - pages + 1) != some false
  let changed := space.lockPages first pages locked
  if cutsStart || cutsEnd then
    return if cutsStart && cutsEnd then changed.splitAt first else changed
  let adjacent (leftStart : Nat) (left : AddressSpace.Region) (rightStart : Nat)
      (right : AddressSpace.Region) :=
    leftStart + left.pageCount == rightStart && left.mayMerge right
  let joinsLeft := start == current && (changed.regions.getEntryLT? current).any fun (a, left) =>
    adjacent a left current { region with locked }
  let next := space.regions.toList.find? fun (a, r) =>
    current < a && a ≤ first + arguments.pages && r.locked == locked
  let joinsRight := next.any fun (a, right) =>
    (space.regions.getEntryLT? a).any (fun (b, left) => adjacent b { left with locked } a right) &&
    withinOneVma? space current (a - current) != some false
  guard (joinsLeft || joinsRight)
  return changed

def walk (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments) (locked : Bool) :
    RangeChoice (walked space arguments) Errno.notListedYet → Option (KernelData × Option Errno)
  | .complete =>
    let pages := walked space arguments
    some (kernel.modifySpace spaceId (·.lockPages arguments.firstPage pages locked),
      if pages == arguments.pages then none else some Errno.ENOMEM)
  | .failed error processed _ =>
    if error != Errno.ENOMEM then none else
      (fixupFailure? space arguments locked processed.val).map fun changed =>
        (kernel.modifySpace spaceId (fun _ => changed), some Errno.ENOMEM)

def overLimit (space : AddressSpace) (arguments : Arguments) (limit : Nat) : Bool :=
  let allowed := limit / BackingStore.pageSize
  let requested := arguments.pages + space.lockedPages
  requested > allowed &&
    requested - space.lockedPagesIn arguments.firstPage (arguments.firstPage + arguments.pages) >
      allowed

def validate (space : AddressSpace) (arguments : Arguments) (limit : Option Nat) : Option Errno :=
  if limit == some 0 then some Errno.EPERM
  else if limit.any (overLimit space arguments) then some Errno.ENOMEM
  else if arguments.wraps then some Errno.EINVAL
  else none

def populated (space : AddressSpace) (arguments : Arguments) : Nat :=
  mappedPrefix space arguments.firstPage arguments.pages (·.permissions.accessible)

def populationFails (space : AddressSpace) (arguments : Arguments) (error : Errno) : Bool :=
  let pages := populated space arguments
  walked space arguments == arguments.pages &&
    ((error == Errno.EAGAIN && pages != 0) ||
      (error == Errno.ENOMEM && space.mappings.toList.any fun (page, mapping) =>
        arguments.firstPage ≤ page && page < arguments.firstPage + pages &&
          mapping.kind == .sharedAnonymous))

def effect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments) (limit : Option Nat)
    (choice : RangeChoice (walked space arguments) Errno.notListedYet) : Option Effect :=
  if let some error := validate space arguments limit then some (.returning error.result kernel)
  else if arguments.pages == 0 then some (.returning 0 kernel)
  else
    let lockedRange := kernel.modifySpace spaceId
      (·.lockPages arguments.firstPage arguments.pages true)
    match choice with
    | .failed error processed _ =>
      if processed.val == arguments.pages && populationFails space arguments error then
        some (.returning error.result lockedRange)
      else (walk kernel spaceId space arguments true choice).map fun (kernel, _) =>
        .returning Errno.ENOMEM.result kernel
    | .complete =>
      (walk kernel spaceId space arguments true choice).map fun (kernel, error) =>
        .returning (if error.isNone && populated space arguments == arguments.pages then 0
          else Errno.ENOMEM.result) kernel

def supported (space : AddressSpace) (arguments : Arguments) : Bool :=
  let pages := walked space arguments
  onlyAnonymous space arguments.firstPage pages && !anyStackPage space arguments.firstPage pages

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  let limit ← if task.credentials.capabilities.ipcLock then pure none else do
    let limit ← (((kernel.limits? task).getD {}).limit RLIMIT_MEMLOCK).require .mlockLimit
    pure (some limit.soft.toNat)
  if (validate space arguments limit).isNone && arguments.pages != 0 then
    if kernel.driverProtects task.space (arguments.firstPage * BackingStore.pageSize)
        (arguments.pages * BackingStore.pageSize) then
      throw (.gap "mlock of a KVM APIC-access page")
    if !supported space arguments then
      throw (.gap "mlock of a file mapping, a stack or another backend")
  let some result := effect kernel task.space space arguments limit
      (← RangeChoice.read (walked space arguments) Errno.notListedYet)
    | throw (.input .invalid)
  applyEffect result

end LinuxUser.Syscalls.Memory.Mlock
