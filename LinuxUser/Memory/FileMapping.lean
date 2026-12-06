import LinuxUser.KernelState

namespace LinuxUser

open Std

namespace KernelData

def fillHoles (s : KernelData) (file : FileId) (indices : List Nat) : KernelData :=
  indices.foldl (init := s) fun s index =>
    match s.fileSystem.contents.get? file with
    | some (.known size pages) =>
      if BackingStore.pageCount size ≤ index || (pages.get? index).isSome then s else
      let (page, s) := s.allocate 1
      { s with
        backing := s.backing.clearPages page 1
        fileSystem := { s.fileSystem with
          contents := s.fileSystem.contents.insert file (.known size (pages.insert index page)) } }
    | _ => s

def syncFile (s : KernelData) (file : FileId) : KernelData :=
  let mapped := s.spaces.foldl (init := []) fun indices _ space =>
    space.mappings.foldl (init := indices) fun indices _ mapping =>
      match mapping.kind.filePage? with
      | some page => if page.file == file then page.index :: indices else indices
      | none => indices
  if mapped.isEmpty then s else
  let s := s.fillHoles file mapped
  match s.fileSystem.contents.get? file with
  | some (.known size pages) =>
    { s with spaces := s.spaces.map fun _ space => { space with
        pages := space.pages.map fun index data =>
          match (space.mapping? index).map AddressSpace.Mapping.kind with
          | some (.privateFile page) =>
            if page.file != file then data
            else if BackingStore.pageCount size ≤ page.index then
              { backing := none, fileState := .file }
            else if data.fileState == .copy then data
            else { backing := pages.get? page.index, fileState := .file }
          | some (.sharedFile page _) =>
            if page.file != file then data
            else if BackingStore.pageCount size ≤ page.index then { data with backing := none }
            else { data with backing := pages.get? page.index }
          | _ => data } }
  | _ => s

def fileMapped (s : KernelData) (file : FileId) : Bool :=
  s.spaces.toList.any fun (_, space) =>
    space.regions.toList.any fun (_, region) => (region.kind.filePage?).any (·.file == file)

def writablyMapped (s : KernelData) (file : FileId) : Bool :=
  s.spaces.toList.any fun (_, space) =>
    space.regions.toList.any fun (_, region) => region.kind.writablyMaps file

end KernelData

def FileSystem.mayBeOnHugetlbfs (files : FileSystem) (file : FileId) : Bool :=
  match (files.metadata.get? file).bind (·.fileSystemType) with
  | none | some .hugetlbfs => true
  | some _ => false

end LinuxUser
