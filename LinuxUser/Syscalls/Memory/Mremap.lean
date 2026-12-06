import LinuxUser.Memory.FileMapping
import LinuxUser.Syscalls.Memory.Munmap
import LinuxUser.Syscalls.Memory.Operations
import LinuxUser.Driver.Memory

namespace LinuxUser.Syscalls.Memory.Mremap

def number : BitVec 64 := 25

structure Arguments where
  address : BitVec 64
  oldLength : BitVec 64
  newLength : BitVec 64
  flags : BitVec 64
  newAddress : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1, raw.arg2, raw.arg3, raw.arg4, raw.arg5⟩

def MREMAP_MAYMOVE : BitVec 64 := 1
def MREMAP_FIXED : BitVec 64 := 2
def MREMAP_DONTUNMAP : BitVec 64 := 4

def Arguments.oldBytes (arguments : Arguments) : Nat := Range.byteLength arguments.oldLength % 2 ^ 64
def Arguments.newBytes (arguments : Arguments) : Nat := Range.byteLength arguments.newLength % 2 ^ 64

def Arguments.growsInPlace (arguments : Arguments) (space : AddressSpace) : Bool :=
  arguments.oldBytes != 0 && arguments.oldBytes < arguments.newBytes &&
    arguments.address.toNat + arguments.newBytes ≤ Range.taskSize &&
    decide (space.Unmapped ((arguments.address.toNat + arguments.oldBytes) / BackingStore.pageSize)
      ((arguments.newBytes - arguments.oldBytes) / BackingStore.pageSize))

structure Bounds where
  limits : ResourceLimits := {}
  floor : Nat := BackingStore.pageSize
  stackGuardGap : Option Nat := none

def Bounds.of (kernel : KernelData) (limits : ResourceLimits) : Bounds :=
  { limits, floor := kernel.placementFloor, stackGuardGap := kernel.stackGuardGap.toOption }

def Bounds.withUnknownLimits (bounds : Bounds) : Bounds := { bounds with limits := {} }

def mmapBaseMinDistance : Nat := 128 * 1024 * 1024

def topDownEnd : Nat := (Range.taskSize - mmapBaseMinDistance) / BackingStore.pageSize

def bottomUpStart : Nat := BackingStore.pageCount (Range.taskSize / 3)

def Bounds.freeRanges (bounds : Bounds) (space : AddressSpace) : List (Nat × Nat) :=
  let limit := Range.taskSize / BackingStore.pageSize
  let lowest := BackingStore.pageCount bounds.floor
  let guard := BackingStore.pageCount (bounds.stackGuardGap.getD 0)
  let (free, ranges) := space.regions.foldl (fun (free, ranges) first region =>
    let stop := if region.growsDown then first - guard else first
    (max free (first + region.pageCount), (free, min stop limit) :: ranges)) (lowest, [])
  (free, limit) :: ranges

def Bounds.places (bounds : Bounds) (space : AddressSpace) (first count : Nat) : Bool :=
  (bounds.freeRanges space).any fun (start, stop) =>
    start ≤ first && first + count ≤ stop && (first + count ≤ topDownEnd || bottomUpStart ≤ first)

def Arguments.exceedsAddressSpaceLimit (arguments : Arguments) (space : AddressSpace) (limits : ResourceLimits) :
    Bool :=
  let added := (arguments.newBytes - arguments.oldBytes) / BackingStore.pageSize
  arguments.oldBytes < arguments.newBytes && (limits.limit RLIMIT_AS).toOption.any fun limit =>
    space.userPageCount + added > limit.soft.toNat / BackingStore.pageSize

def validate (arguments : Arguments) : Option Errno :=
  if arguments.flags &&& ~~~(MREMAP_MAYMOVE ||| MREMAP_FIXED ||| MREMAP_DONTUNMAP) != 0 || arguments.address.toNat % BackingStore.pageSize != 0 ||
      arguments.newBytes == 0 || arguments.newBytes > Range.taskSize then some Errno.EINVAL
  else if arguments.flags &&& (MREMAP_FIXED ||| MREMAP_DONTUNMAP) != 0 &&
      arguments.flags &&& MREMAP_MAYMOVE == 0 then some Errno.EINVAL
  else none

def Arguments.usesDestination (arguments : Arguments) (space : AddressSpace) : Bool :=
  (validate arguments).isNone && (space.mappingAt? arguments.address.toNat).any fun mapping =>
    if arguments.oldBytes == 0 then mapping.kind matches .sharedFile .. | .sharedAnonymous
    else withinOneVma? space (arguments.address.toNat / BackingStore.pageSize)
      (arguments.oldBytes / BackingStore.pageSize) == some true

def Arguments.Candidate (arguments : Arguments) (space : AddressSpace) (bounds : Bounds)
    (address : Nat) : Prop :=
  address = arguments.address.toNat ∨
    (arguments.flags &&& MREMAP_MAYMOVE != 0 ∧ arguments.oldBytes < arguments.newBytes ∧
      arguments.growsInPlace space = false ∧
      address % BackingStore.pageSize = 0 ∧ address + arguments.newBytes ≤ Range.taskSize ∧
      space.Unmapped (address / BackingStore.pageSize) (arguments.newBytes / BackingStore.pageSize) ∧
      (arguments.usesDestination space = false ∨
        (arguments.exceedsAddressSpaceLimit space bounds.limits = false ∧
          bounds.places space (address / BackingStore.pageSize)
            (arguments.newBytes / BackingStore.pageSize) = true)))

instance (arguments : Arguments) (space : AddressSpace) (bounds : Bounds) (address : Nat) :
    Decidable (arguments.Candidate space bounds address) := by
  unfold Arguments.Candidate
  infer_instance

def Arguments.touchesStack (arguments : Arguments) (space : AddressSpace) : Bool :=
  anyStackPage space (arguments.address.toNat / BackingStore.pageSize)
    (max 1 (arguments.oldBytes / BackingStore.pageSize))

def prepErrnos : List Errno := [Errno.ENOMEM, Errno.EINVAL, Errno.EPERM, Errno.EFAULT]

def firstPrepErrnos : List Errno := [Errno.EPERM]

def Arguments.tail (arguments : Arguments) : Munmap.Arguments :=
  ⟨arguments.address + BitVec.ofNat 64 arguments.newBytes,
    BitVec.ofNat 64 (arguments.oldBytes - arguments.newBytes)⟩

def Arguments.tailUnmapped (arguments : Arguments) (space : AddressSpace) : Bool :=
  decide (space.Unmapped ((arguments.address.toNat + arguments.newBytes) / BackingStore.pageSize)
    ((arguments.oldBytes - arguments.newBytes) / BackingStore.pageSize))

def Arguments.reachedErrnos (arguments : Arguments) (space : AddressSpace)
    (mapping : AddressSpace.Mapping) : List Errno :=
  if arguments.newBytes < arguments.oldBytes then
    if arguments.address.toNat + arguments.oldBytes > Range.taskSize ||
        arguments.tailUnmapped space then firstPrepErrnos
    else Munmap.failureErrnos
  else if arguments.newBytes == arguments.oldBytes then firstPrepErrnos
  else if arguments.oldBytes == 0 then
    if mapping.kind matches .sharedFile .. | .sharedAnonymous then prepErrnos else firstPrepErrnos
  else if withinOneVma? space (arguments.address.toNat / BackingStore.pageSize)
      (arguments.oldBytes / BackingStore.pageSize) == some false then firstPrepErrnos
  else prepErrnos

def mapCountErrnos : List Errno := [Errno.ENOMEM]

def failureErrnos (space : AddressSpace) (arguments : Arguments) : List Errno :=
  mapCountErrnos ++ match space.mappingAt? arguments.address.toNat with
  | none => []
  | some mapping =>
    (arguments.reachedErrnos space mapping).filter fun error =>
      !mapping.growsDown || [Errno.ENOMEM, Errno.EPERM].contains error

def mayFailWith (space : AddressSpace) (arguments : Arguments) (error : Errno) : Bool :=
  (validate arguments).isSome || (failureErrnos space arguments).contains error

def Arguments.hasDestination (arguments : Arguments) (space : AddressSpace) (bounds : Bounds) :
    Bool :=
  let count := arguments.newBytes / BackingStore.pageSize
  (bounds.freeRanges space).any fun (start, stop) =>
    start + count ≤ min stop topDownEnd || max start bottomUpStart + count ≤ stop

def Arguments.mayMove (arguments : Arguments) : Bool :=
  (validate arguments).isNone && arguments.flags &&& (MREMAP_FIXED ||| MREMAP_DONTUNMAP) == 0 &&
    arguments.flags &&& MREMAP_MAYMOVE != 0 && arguments.oldBytes != 0 &&
    arguments.oldBytes < arguments.newBytes

def Arguments.reachesMove? (arguments : Arguments) (files : FileSystem) (space : AddressSpace)
    (bounds : Bounds) : Option Bool :=
  let mergeable := (space.mappingAt? arguments.address.toNat).any fun mapping =>
    match mapping.kind with
    | .privateAnonymous => true
    | .privateFile page => (files.metadata.get? page.file).all (·.dax != some true)
    | _ => false
  if arguments.mayMove && !arguments.growsInPlace space && mergeable &&
      !arguments.exceedsAddressSpaceLimit space bounds.limits && arguments.hasDestination space bounds then
    withinOneVma? space (arguments.address.toNat / BackingStore.pageSize)
      (arguments.oldBytes / BackingStore.pageSize)
  else some false

def unknownGrowth : String := "mremap growth needs known VMA boundaries and file contents"

def unsignalledInterruption : String :=
  "mremap move interrupted with ERESTARTSYS while no signal is pending for the caller"

def checkInterruptible (arguments : Arguments) (files : FileSystem) (space : AddressSpace)
    (bounds : Bounds) : SysM Unit :=
  match arguments.reachesMove? files space bounds with
  | none => throw (.gap unknownGrowth)
  | some false => throw (.input .invalid)
  | some true => pure ()

inductive Choice (space : AddressSpace) (arguments : Arguments) (bounds : Bounds) where
  | resized (address : { address : Nat // arguments.Candidate space bounds address })
  | failed (error : Errno) (allowed : mayFailWith space arguments error = true)

def Choice.toAnswers {space : AddressSpace} {arguments : Arguments} {bounds : Bounds} :
    Choice space arguments bounds → List Answer
  | .resized address => [.value address.val]
  | .failed error _ => [.error error]

def Choice.read (files : FileSystem) (space : AddressSpace) (arguments : Arguments)
    (bounds : Bounds) : SysM (Choice space arguments bounds) := do
  match ← readAnswer with
  | .value address =>
    if valid : arguments.Candidate space bounds address then return .resized ⟨address, valid⟩
    else throw (.input .invalid)
  | .error error =>
    if allowed : mayFailWith space arguments error = true then return .failed error allowed
    else throw (.input .invalid)
  | .interrupt =>
    checkInterruptible arguments files space bounds
    throw (.environment unsignalledInterruption)
  | _ => throw (.input .invalid)

def resize (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments) (address : Nat) : Option KernelData := do
  let oldStart := arguments.address.toNat / BackingStore.pageSize
  let oldCount := arguments.oldBytes / BackingStore.pageSize
  let newStart := address / BackingStore.pageSize
  let newCount := arguments.newBytes / BackingStore.pageSize
  if oldStart == newStart && newCount ≤ oldCount then
    return kernel.unmapPages spaceId (oldStart + newCount) (oldCount - newCount)
  let (regionStart, source) ← space.region? oldStart
  let inPlace := oldStart == newStart
  let retainedPrefix := if inPlace then oldStart - regionStart else 0
  let installStart := if inPlace then regionStart else newStart
  let savedStart := oldStart - retainedPrefix
  let savedCount := retainedPrefix + oldCount
  let region := if inPlace then { source with pageCount := retainedPrefix + newCount }
    else source.slice (oldStart - regionStart) newCount
  let file := region.kind.filePage?.map (·.file)
  if let some file := file then
    let some (.known _ _) := kernel.fileSystem.contents.get? file | none
    pure ()
  let added := newCount - oldCount
  let (backing, allocated) := if file.isNone then kernel.allocateZeroed added else (0, kernel)
  let removed := allocated.unmapPages spaceId oldStart oldCount
  let installed := removed.modifySpace spaceId fun target =>
    target.mapRegion installStart region fun offset =>
      if offset < savedCount then (space.pages.get? (savedStart + offset)).getD { backing := none }
      else { backing := if file.isNone then some (backing + offset - savedCount) else none }
  return match file with
    | some file => installed.syncFile file
    | none => installed

def resizedEffect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments) (bounds : Bounds)
    (address : { address : Nat // arguments.Candidate space bounds address }) :
    Option Effect := do
  match space.mappingAt? arguments.address.toNat with
  | none => return .returning Errno.EFAULT.result kernel
  | some mapping =>
    if arguments.oldBytes == 0 then
      match mapping.kind with
      | .sharedFile .. | .sharedAnonymous =>
        if address.val == arguments.address.toNat then return .returning Errno.ENOMEM.result kernel
        else
          let kernel ← resize kernel spaceId space arguments address.val
          return .returning (BitVec.ofNat 64 address.val) kernel
      | _ => return .returning Errno.EINVAL.result kernel
    else if arguments.newBytes < arguments.oldBytes &&
        arguments.address.toNat + arguments.oldBytes > Range.taskSize then return .returning Errno.EINVAL.result kernel
    else
      if arguments.oldBytes < arguments.newBytes then
        let within ← withinOneVma? space (arguments.address.toNat / BackingStore.pageSize)
          (arguments.oldBytes / BackingStore.pageSize)
        if !within then return .returning Errno.EFAULT.result kernel
      if arguments.oldBytes < arguments.newBytes && address.val == arguments.address.toNat &&
        (!arguments.growsInPlace space || arguments.exceedsAddressSpaceLimit space bounds.limits) then
        return .returning Errno.ENOMEM.result kernel
      else return .returning (BitVec.ofNat 64 address.val) (← resize kernel spaceId space arguments address.val)

def effect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments) {bounds : Bounds} (choice : Choice space arguments bounds) :
    Option Effect :=
  if let some error := validate arguments then some (.returning error.result kernel)
  else match choice with
  | .failed error _ =>
    if tailFails : (space.mappingAt? arguments.address.toNat).isSome ∧
        arguments.newBytes < arguments.oldBytes ∧ Munmap.valid arguments.tail = true ∧
        Munmap.mayFailWith space arguments.tail error = true then
      some (Munmap.effect kernel spaceId arguments.tail (.failed error tailFails.2.2.2))
    else some (.returning error.result kernel)
  | .resized address => resizedEffect kernel spaceId space arguments bounds address

def Arguments.refusesStackGrowth (arguments : Arguments) (space : AddressSpace) : Bool :=
  arguments.flags &&& MREMAP_MAYMOVE == 0 && arguments.oldBytes < arguments.newBytes &&
    !arguments.growsInPlace space

def supported (space : AddressSpace) (arguments : Arguments) : Bool :=
  (validate arguments).isSome || (arguments.flags &&& (MREMAP_FIXED ||| MREMAP_DONTUNMAP) == 0 &&
    !space.mappings.toList.any (fun (page, mapping) =>
      arguments.address.toNat / BackingStore.pageSize ≤ page &&
      page < arguments.address.toNat / BackingStore.pageSize + max 1 (arguments.oldBytes / BackingStore.pageSize) &&
      (mapping.kind == .other || mapping.kind == .elfImage ||
        (mapping.kind == .sharedAnonymous && arguments.oldBytes < arguments.newBytes))) &&
    !(arguments.oldBytes < arguments.newBytes &&
      space.lockedPagesIn (arguments.address.toNat / BackingStore.pageSize)
        (arguments.address.toNat / BackingStore.pageSize +
          max 1 (arguments.oldBytes / BackingStore.pageSize)) != 0) &&
    (arguments.refusesStackGrowth space ||
      !arguments.touchesStack space))

def unknownFileSystem : String :=
  "mremap of a file mapping whose filesystem type is unrecorded or unspecified"

def sizesKnown (files : FileSystem) (space : AddressSpace) (arguments : Arguments) : Bool :=
  (validate arguments).isSome ||
    match (space.mappingAt? arguments.address.toNat).bind (·.kind.filePage?) with
    | none => true
    | some page => (files.metadata.get? page.file).any fun metadata =>
        metadata.fileSystemType.any (·.properties.implementation.isSome)

def checkModeled (arguments : Arguments) (refusal : Stop) : SysM Unit := do
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  if (validate arguments).isNone && arguments.oldBytes != 0 &&
      kernel.driverProtects task.space arguments.address.toNat arguments.oldBytes then
    throw (.gap "mremap of a KVM APIC-access page")
  if !supported space arguments then throw refusal
  if !sizesKnown kernel.fileSystem space arguments then throw (.gap unknownFileSystem)

def getBounds : SysM Bounds := do
  return Bounds.of (← get).kernel (← getProcess).limits

def complete (arguments : Arguments) : SysM Outcome := do
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  let choice ← Choice.read kernel.fileSystem space arguments (← getBounds)
  let some result := effect kernel task.space space arguments choice | throw (.gap unknownGrowth)
  return .returns (← applyEffect result)

def unsupportedAtResume : String :=
  "mremap resumed on a state where the model does not specify its request"

def execute (arguments : Arguments) : SysM Outcome := do
  if ← readIfNext .yield then
    if (validate arguments).isSome || !(← get).kernel.hasOtherTask (← getCurrent) then
      throw (.input .invalid)
    return ← block (.mremap arguments.address arguments.oldLength arguments.newLength
      arguments.flags arguments.newAddress)
  checkModeled arguments .unsupported
  complete arguments

def resumeInterrupted (arguments : Arguments) : SysM Outcome := do
  checkModeled arguments (.gap unsupportedAtResume)
  checkInterruptible arguments (← get).kernel.fileSystem (← getAddressSpace)
    (← getBounds).withUnknownLimits
  if !(← getCurrentTask).signalPending then throw (.environment unsignalledInterruption)
  return .returns Errno.ERESTARTSYS.result

def resume (arguments : Arguments) : SysM Outcome := do
  if ← readIfNext .interrupt then
    return ← resumeInterrupted arguments
  checkModeled arguments (.gap unsupportedAtResume)
  complete arguments

end LinuxUser.Syscalls.Memory.Mremap
