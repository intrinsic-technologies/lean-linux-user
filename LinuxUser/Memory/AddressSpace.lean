import LinuxUser.BackingStore
import LinuxUser.FileSystem.FileMetadata

namespace LinuxUser

namespace AddressSpace

def userAddressLimit : Nat := 2 ^ 47 - BackingStore.pageSize

def isUserAddress (address : Nat) : Bool := address < userAddressLimit

abbrev UserAddress (address : Nat) : Prop := isUserAddress address = true

def isUserRange (address length : Nat) : Bool :=
  address ≤ userAddressLimit && length ≤ userAddressLimit - address

abbrev UserRange (address length : Nat) : Prop := isUserRange address length = true

structure Permissions where
  read : Bool := false
  write : Bool := false
  execute : Bool := false
  deriving DecidableEq, Inhabited

inductive Access where
  | read
  | write
  | execute
  deriving DecidableEq, Inhabited

def Permissions.allows (permissions : Permissions) : Access → Bool
  | .read => permissions.read || permissions.write || permissions.execute
  | .write => permissions.write
  | .execute => permissions.execute

def Permissions.accessible (permissions : Permissions) : Bool :=
  permissions.read || permissions.write || permissions.execute

structure FilePage where
  file : FileId
  index : Nat
  deriving DecidableEq, Inhabited

inductive FilePageState where
  | file
  | copy
  deriving DecidableEq, Inhabited

inductive BackingKind where
  | privateAnonymous
  | sharedAnonymous
  | elfImage
  | other
  | privateFile (page : FilePage)
  | sharedFile (page : FilePage) (mayWrite : Bool)
  deriving DecidableEq, Inhabited

def BackingKind.anonymous : BackingKind → Bool
  | .privateAnonymous | .sharedAnonymous => true
  | _ => false

def BackingKind.filePage? : BackingKind → Option FilePage
  | .privateFile page | .sharedFile page _ => some page
  | _ => none

def BackingKind.advance (kind : BackingKind) (pages : Nat) : BackingKind :=
  match kind with
  | .privateFile page => .privateFile { page with index := page.index + pages }
  | .sharedFile page mayWrite => .sharedFile { page with index := page.index + pages } mayWrite
  | _ => kind

def BackingKind.writablyMaps (kind : BackingKind) (file : FileId) : Bool :=
  match kind with
  | .sharedFile page mayWrite => mayWrite && page.file == file
  | _ => false

structure Mapping where
  backing : Option BackingStore.PageId
  permissions : Permissions
  kind : BackingKind := .privateAnonymous
  growsDown : Bool := false
  fileState : FilePageState := .file
  deriving DecidableEq, Inhabited

def Mapping.present (mapping : Mapping) : Bool :=
  mapping.backing.isSome

def Mapping.pastEnd (mapping : Mapping) : Bool :=
  mapping.backing.isNone && mapping.kind.filePage?.isSome

def Mapping.showsFile (mapping : Mapping) : Bool :=
  match mapping.backing, mapping.kind, mapping.fileState with
  | some _, .privateFile _, .file => true
  | _, _, _ => false

def Mapping.pagePermissions (mapping : Mapping) : Permissions :=
  match mapping.backing, mapping.kind, mapping.fileState with
  | none, _, _ => {}
  | some _, .privateFile _, .file =>
    { mapping.permissions with read := mapping.permissions.read || mapping.permissions.write
                               write := false }
  | some _, _, _ => mapping.permissions

def Mapping.mayTake (mapping : Mapping) (permissions : Permissions) : Bool :=
  match mapping.kind with
  | .sharedFile _ false => !permissions.write
  | _ => true

def Mapping.kernelAllows (mapping : Mapping) (access : Access) : Bool :=
  mapping.permissions.allows access && mapping.present

structure ProgramBreak where
  start : Nat
  current : Nat
  deriving DecidableEq, Inhabited

structure Page where
  backing : Option BackingStore.PageId
  fileState : FilePageState := .file
  deriving DecidableEq, Inhabited

def Page.ofMapping (mapping : Mapping) : Page :=
  { backing := mapping.backing, fileState := mapping.fileState }

structure Region where
  pageCount : Nat
  permissions : Permissions
  kind : BackingKind := .privateAnonymous
  growsDown : Bool := false
  wipeOnFork : Bool := false
  locked : Bool := false
  deriving DecidableEq, Inhabited

def Region.slice (region : Region) (offset count : Nat) : Region :=
  { region with pageCount := count, kind := region.kind.advance offset }

def Region.mapping (region : Region) (offset : Nat) (page : Page) : Mapping :=
  { backing := page.backing, permissions := region.permissions
    kind := region.kind.advance offset, growsDown := region.growsDown
    fileState := page.fileState }

def Region.mayMerge (left right : Region) : Bool :=
  left.permissions == right.permissions && left.growsDown == right.growsDown &&
    left.locked == right.locked && left.wipeOnFork == right.wipeOnFork &&
    left.kind.advance left.pageCount == right.kind

end AddressSpace

structure AddressSpace where
  executable : Option FileId := none
  interpreter : Option FileId := none
  regions : Std.TreeMap Nat AddressSpace.Region := {}
  pages : Std.TreeMap Nat AddressSpace.Page := {}
  programBreak : AddressSpace.ProgramBreak := ⟨0, 0⟩
  imageDataBytes : Option Nat := none
  deriving Inhabited

namespace AddressSpace

def region? (space : AddressSpace) (page : Nat) : Option (Nat × Region) :=
  (space.regions.getEntryLE? page).filter fun (start, region) => page < start + region.pageCount

def mapping? (space : AddressSpace) (page : Nat) : Option Mapping := do
  let data ← space.pages.get? page
  let (start, region) ← space.region? page
  return region.mapping (page - start) data

def userPageCount (space : AddressSpace) : Nat :=
  space.pages.size - space.pages[userAddressLimit / BackingStore.pageSize...*].iter.length

def mappings (space : AddressSpace) : Std.TreeMap Nat Mapping :=
  space.pages.filterMap fun page data =>
    (space.region? page).map fun (start, region) => region.mapping (page - start) data

def valid (space : AddressSpace) : Bool :=
  let (_, ordered, count) := space.regions.toList.foldl
    (fun (previousEnd, valid, count) (start, region) =>
      (start + region.pageCount, valid && 0 < region.pageCount && previousEnd ≤ start,
        count + region.pageCount)) (0, true, 0)
  ordered && count == space.pages.size &&
    space.pages.toList.all (fun (page, data) =>
      (space.region? page).any fun (_, region) =>
        match region.kind with
        | .privateFile _ => true
        | _ => data.fileState == .file)

def mappingAt? (space : AddressSpace) (address : Nat) : Option Mapping :=
  space.mapping? (address / BackingStore.pageSize)

def resolve (space : AddressSpace) (address : Nat) : Option (Mapping × BackingStore.PageId × Nat) :=
  (space.mappingAt? address).bind fun m =>
    m.backing.map fun page => (m, page, address % BackingStore.pageSize)

def readByte (space : AddressSpace) (backing : BackingStore) (address : Nat) : UInt8 :=
  match space.resolve address with
  | some (_, page, offset) => backing.read page offset
  | none => 0

def writeByte (space : AddressSpace) (backing : BackingStore) (address : Nat)
    (byte : UInt8) : BackingStore :=
  match space.resolve address with
  | some (_, page, offset) => backing.write page offset byte
  | none => backing

def accessiblePrefix (space : AddressSpace) (backing : BackingStore) (access : Access)
    (address length : Nat) : Nat :=
  if length = 0 then 0 else
  go address (BackingStore.pagesSpanned address length) - address
where
  go (last : Nat) : Nat → Nat
    | 0 => last
    | pages + 1 =>
      match space.mapping? (last / BackingStore.pageSize) with
      | some mapping =>
        if mapping.kernelAllows access && mapping.backing.any backing.allocated then
          let pageEnd := (last / BackingStore.pageSize + 1) * BackingStore.pageSize
          go (min (address + length) pageEnd) pages
        else last
      | none => last

def showsFileIn (space : AddressSpace) (address length : Nat) : Bool :=
  length != 0 && go (address / BackingStore.pageSize) (BackingStore.pagesSpanned address length)
where
  go (page : Nat) : Nat → Bool
    | 0 => false
    | pages + 1 => (space.mapping? page).any (·.showsFile) || go (page + 1) pages

def readBytes (space : AddressSpace) (backing : BackingStore) (address length : Nat) :
    Option (List UInt8) := do
  guard (space.accessiblePrefix backing .read address length == length)
  return (List.range length).map fun offset => space.readByte backing (address + offset)

def writeBytes (space : AddressSpace) (backing : BackingStore) (address : Nat)
    (bytes : List UInt8) : Option BackingStore := do
  guard (space.accessiblePrefix backing .write address bytes.length == bytes.length &&
    !space.showsFileIn address bytes.length)
  return bytes.zipIdx.foldl (fun backing (byte, offset) =>
    space.writeByte backing (address + offset) byte) backing

def readByte? (space : AddressSpace) (backing : BackingStore) (access : Access)
    (address : Nat) : Option UInt8 := do
  let (mapping, page, offset) ← space.resolve address
  if mapping.permissions.allows access then some (backing.read page offset) else none

structure ReadPrefixResult where
  bytes : List UInt8
  firstFault : Option Nat

def readPrefix (space : AddressSpace) (backing : BackingStore) (access : Access) :
    Nat → Nat → ReadPrefixResult
  | _, 0 => ⟨[], none⟩
  | address, length + 1 =>
    if !isUserAddress address then ⟨[], some address⟩ else
    match space.readByte? backing access address with
    | none => ⟨[], some address⟩
    | some byte =>
      let suffix := space.readPrefix backing access (address + 1) length
      ⟨byte :: suffix.bytes, suffix.firstFault⟩

def Region.outside (region : Region) (first start count : Nat) : List (Nat × Region) :=
  let stop := start + count
  let last := first + region.pageCount
  if last ≤ start || stop ≤ first then [(first, region)] else
    (if first < start then [(first, region.slice 0 (start - first))] else []) ++
    (if stop < last then
      [(stop, region.slice (stop - first) (last - stop))]
    else [])

def unmapPages (space : AddressSpace) (start count : Nat) : AddressSpace :=
  if count == 0 then space else
  let pieces := space.regions.toList.flatMap fun (first, region) => region.outside first start count
  let regions := pieces.foldl (fun regions (first, region) => regions.insert first region) {}
  { space with regions, pages := space.pages.filter fun page _ => page < start || start + count ≤ page }

def splitAt (space : AddressSpace) (page : Nat) : AddressSpace :=
  match space.region? page with
  | none => space
  | some (first, region) =>
    if page == first then space else
      let right := region.slice (page - first) (region.pageCount - (page - first))
      { space with regions :=
          (space.regions.insert first (region.slice 0 (page - first))).insert page right }

def splitRange (space : AddressSpace) (start count : Nat) : AddressSpace :=
  if count == 0 then space else (space.splitAt start).splitAt (start + count)

def duplicate (space : AddressSpace) (backing : BackingStore) : AddressSpace × BackingStore :=
  space.pages.foldl (fun (child, store) page data => Id.run do
    let some (_, region) := space.region? page | return (child, store)
    let some source := data.backing | return (child, store)
    match region.kind, data.fileState with
    | .sharedAnonymous, _ | .sharedFile .., _ | .privateFile _, .file => return (child, store)
    | _, _ =>
      let (target, store) := store.allocate
      let store := if region.wipeOnFork then store.clearPages target 1
        else store.copyPage source target
      return ({ child with pages := child.pages.insert page { data with backing := some target } }, store))
    ({ space with regions := space.regions.map fun _ r => { r with locked := false } }, backing)

def mapRegion (space : AddressSpace) (start : Nat) (region : Region)
    (pageAt : Nat → Page) : AddressSpace :=
  if region.pageCount == 0 then space else
  let cleared := space.unmapPages start region.pageCount
  { cleared with
    regions := cleared.regions.insert start region
    pages := (List.range region.pageCount).foldl
      (fun pages offset => pages.insert (start + offset) (pageAt offset)) cleared.pages }

def mapPages (space : AddressSpace) (start backingStart count : Nat)
    (permissions : Permissions) (kind : BackingKind := .privateAnonymous)
    (growsDown : Bool := false) : AddressSpace :=
  space.mapRegion start { pageCount := count, permissions, kind, growsDown }
    (fun offset => { backing := some (backingStart + offset) })

def map (space : AddressSpace) (page : Nat) (mapping : Mapping) : AddressSpace :=
  space.mapRegion page
    { pageCount := 1, permissions := mapping.permissions, kind := mapping.kind
      growsDown := mapping.growsDown }
    (fun _ => .ofMapping mapping)

def setPage (space : AddressSpace) (page : Nat) (data : Page) : AddressSpace :=
  { space with pages := space.pages.modify page (fun _ => data) }

def modifyRegions (space : AddressSpace) (start count : Nat) (change : Region → Region) :
    AddressSpace :=
  let stop := start + count
  let changed := space.regions.toList.any fun (first, region) =>
    first < stop && start < first + region.pageCount && change region != region
  if count == 0 || !changed then space else
  let differs (space : AddressSpace) (page : Nat) : Bool :=
    (space.region? page).any fun (_, region) => change region != region
  let space := if differs space start then space.splitAt start else space
  let space := if differs space stop then space.splitAt stop else space
  { space with regions := space.regions.map fun first region =>
      if start ≤ first && first < stop then change region else region }

def protectPages (space : AddressSpace) (start count : Nat) (permissions : Permissions) : AddressSpace :=
  space.modifyRegions start count ({ · with permissions })

def lockPages (space : AddressSpace) (start count : Nat) (locked : Bool) : AddressSpace :=
  space.modifyRegions start count ({ · with locked })

def lockedPagesIn (space : AddressSpace) (start stop : Nat) : Nat :=
  space.regions.foldl (fun total first region =>
    if region.locked then total + (min stop (first + region.pageCount) - max start first)
    else total) 0

def lockedAt (space : AddressSpace) (page : Nat) : Bool :=
  (space.region? page).any (·.2.locked)

def lockedPages (space : AddressSpace) : Nat :=
  space.regions.foldl (fun total _ region =>
    if region.locked then total + region.pageCount else total) 0

def unmap (space : AddressSpace) (page : Nat) : AddressSpace := space.unmapPages page 1

def Unmapped (space : AddressSpace) (start count : Nat) : Prop :=
  space.regions.toList.all
    (fun (first, region) => count == 0 || first + region.pageCount ≤ start || start + count ≤ first) = true

instance (space : AddressSpace) (start count : Nat) : Decidable (space.Unmapped start count) :=
  inferInstanceAs (Decidable (_ = true))

def copyFilePage (space : AddressSpace) (backing : BackingStore) (page : Nat) :
    Option (Mapping × BackingStore) :=
  match space.mapping? page with
  | some mapping =>
    match mapping.backing, mapping.kind, mapping.fileState with
    | some shown, .privateFile _, .file =>
      let (copy, backing) := backing.allocate 1
      some ({ mapping with backing := some copy, fileState := .copy },
        backing.copyPage shown copy)
    | _, _, _ => none
  | none => none

end AddressSpace

end LinuxUser
