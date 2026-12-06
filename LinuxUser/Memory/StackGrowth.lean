import LinuxUser.KernelState

namespace LinuxUser.StackGrowth

open AddressSpace

inductive Outcome where
  | notStack
  | refuses
  | grows (start count : Nat) (permissions : Permissions) (kind : BackingKind)
  deriving DecidableEq, Inhabited

def stackEnd (space : AddressSpace) (stackStart : Nat) : Nat :=
  match space.region? stackStart with
  | some (first, region) => first + region.pageCount
  | none => stackStart

def outcome (s : KernelData) (spaceId : AddressSpaceId) (limits : ResourceLimits) (address : Nat) :
    Outcome :=
  match s.space? spaceId with
  | none => .notStack
  | some space =>
  let start := address / BackingStore.pageSize
  let mappings := space.mappings
  if mappings.contains start then .notStack else
  match mappings.getEntryGT? start with
  | none => .notStack
  | some (stackStart, stack) =>
  if !stack.growsDown then .notStack else
  let pageSize := BackingStore.pageSize
  let count := stackStart - start
  let below := mappings.getEntryLT? start
  let soft := fun resource => ((limits.limit resource).map (·.soft.toNat)).toOption
  let minimum := start * pageSize < s.mmapMinAddrAtLeast
  let guard := below.any fun (page, mapping) =>
    !mapping.growsDown && mapping.permissions.accessible &&
      s.stackGuardGap.toOption.any fun gap => (start - (page + 1)) * pageSize < gap
  let addressSpace := (soft RLIMIT_AS).any fun limit =>
    space.userPageCount + count > limit / pageSize
  let stackLimit := (soft RLIMIT_STACK).any fun limit =>
    (stackEnd space stackStart - start) * pageSize > limit
  if minimum || guard || addressSpace || stackLimit then .refuses
  else .grows start count stack.permissions stack.kind

def grow (s : KernelData) (spaceId : AddressSpaceId) (start count : Nat) (permissions : Permissions)
    (kind : BackingKind) : KernelData :=
  if count == 0 then s else
  (s.mapFreshPages spaceId start count permissions kind (growsDown := true)).modifySpace spaceId
    fun space =>
      match space.regions.get? start, space.regions.get? (start + count) with
      | some added, some previous =>
        let added := { added with wipeOnFork := previous.wipeOnFork }
        if !added.mayMerge previous then space else
        let extended := { added with pageCount := count + previous.pageCount }
        { space with regions := (space.regions.erase (start + count)).insert start extended }
      | _, _ => space

def accessOutcome (s : KernelData) (spaceId : AddressSpaceId) (limits : ResourceLimits)
    (access : AddressSpace.Access) (address length : Nat) : Outcome :=
  match s.space? spaceId with
  | none => .notStack
  | some space =>
    let reached := space.accessiblePrefix s.backing access address length
    if reached < length then outcome s spaceId limits (address + reached) else .notStack

def copyGapReason : String := "a kernel copy that could grow a stack"

end LinuxUser.StackGrowth
