import LinuxUser.KernelState

namespace LinuxUser

def littleEndian (bytes : List UInt8) : Nat :=
  bytes.zipIdx.foldl (fun value (byte, index) => value + byte.toNat * 2 ^ (8 * index)) 0

def littleEndianAt (bytes : List UInt8) (offset size : Nat) : Nat :=
  littleEndian ((bytes.drop offset).take size)

def littleEndianBytes (value size : Nat) : List UInt8 :=
  (List.range size).map fun index => UInt8.ofNat (value / 2 ^ (8 * index))

namespace KernelData

def hugePagePages : Nat := 512

def pastEndMayBeMapped (s : KernelData) (mapping : AddressSpace.Mapping) : Bool :=
  mapping.pastEnd &&
    match mapping.kind.filePage? with
    | none => false
    | some page =>
      if (s.fileSystem.metadata.get? page.file).any
          (·.fileSystemType.any (!·.properties.mapsPastEndHugePage)) then false
      else
        match s.fileSystem.contents.get? page.file with
        | some (.known size _) =>
          let pages := BackingStore.pageCount size
          0 < pages && page.index / hugePagePages == (pages - 1) / hugePagePages
        | _ => true

def pastEndGapReason : String :=
  "an access to a page past the end of its file that Linux may have mapped: within the huge " ++
    "page that holds the last page of a file not known to be on ext4"

def pastEndStop? (s : KernelData) (id : AddressSpaceId) (access : AddressSpace.Access)
    (address length : Nat) : Option Nat := do
  let space ← s.space? id
  let reached := space.accessiblePrefix s.backing access address length
  guard (reached < length)
  let mapping ← space.mappingAt? (address + reached)
  guard (mapping.permissions.allows access && s.pastEndMayBeMapped mapping)
  return reached

def copyFilePage (s : KernelData) (id : AddressSpaceId) (page : Nat) : Option KernelData := do
  let space ← s.space? id
  let (copy, backing) ← space.copyFilePage s.backing page
  return { s with backing }.modifySpace id (·.setPage page (.ofMapping copy))

def copyFilePages (s : KernelData) (id : AddressSpaceId) (address length : Nat) : KernelData :=
  if length = 0 then s else
  go s (address / pageSize) (BackingStore.pagesSpanned address length)
where
  go (s : KernelData) (page : Nat) : Nat → KernelData
    | 0 => s
    | pages + 1 =>
      if !AddressSpace.isUserAddress (page * pageSize) then s else
      match (s.space? id).bind (·.mapping? page) with
      | none => s
      | some mapping =>
        if !mapping.kernelAllows .write then s else
        go ((s.copyFilePage id page).getD s) (page + 1) pages

def copyToUser (s : KernelData) (address : Nat) (bytes : List UInt8) : Option KernelData := do
  let task ← s.currentTask?
  let s := s.copyFilePages task.space address bytes.length
  let space ← s.currentSpace?
  let backing ← space.writeBytes s.backing address bytes
  return { s with backing }

def failedStore (s : KernelData) (address length : Nat) : KernelData :=
  match s.currentTask? with
  | none => s
  | some task =>
    if length = 0 then s else
    let first := address / pageSize
    let pages := BackingStore.pagesSpanned address length
    let copied := ((List.range pages).map (first + ·)).takeWhile fun page =>
      AddressSpace.isUserAddress (page * pageSize) &&
        ((s.space? task.space).bind (·.mapping? page)).any fun mapping =>
          mapping.showsFile && mapping.permissions.write
    if copied.length = pages then s else
    copied.foldl (fun s page => (s.copyFilePage task.space page).getD s) s

end KernelData

end LinuxUser
