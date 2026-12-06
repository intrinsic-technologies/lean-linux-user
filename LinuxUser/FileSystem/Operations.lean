import LinuxUser.FileSystem.State

namespace LinuxUser

def Directory.insert (directory : Directory) (name : List UInt8) (file : FileId) : Directory :=
  { directory with entries := directory.entries.insert name (.known file) }

def FileSystem.modifyDirectory (files : FileSystem) (file : FileId)
    (modify : Directory → Directory) : FileSystem :=
  { files with directories := files.directories.modify file modify }

def FileSystem.setContents (files : FileSystem) (file : FileId)
    (contents : FileContents) : FileSystem :=
  { files with contents := files.contents.insert file contents }

def FileSystem.createRegular (files : FileSystem) (parent : FileId) (name : List UInt8)
    (metadata : FileMetadata) (file : FileId := files.freshFile) : FileSystem :=
  let files := files.modifyDirectory parent (·.insert name file)
  { files with
    nextFile := file + 1
    metadata := files.metadata.insert file metadata
    contents := files.contents.insert file (.known 0 {}) }

private def keepPages (pages : Std.TreeMap Nat BackingStore.PageId compare) (count : Nat) :
    Std.TreeMap Nat BackingStore.PageId compare :=
  pages.toList.foldl (init := {}) fun kept (index, page) =>
    if index < count then kept.insert index page else kept

def FileContents.truncate (backing : BackingStore) (contents : FileContents) (size : Nat) :
    BackingStore × FileContents :=
  match contents with
  | .unknown _ =>
    if size = 0 then (backing, .known 0 {}) else (backing, .unknown (some size))
  | .known oldSize pages =>
    if oldSize ≤ size then (backing, .known size pages)
    else
      let count := (size + BackingStore.pageSize - 1) / BackingStore.pageSize
      let kept := keepPages pages count
      let tail := size % BackingStore.pageSize
      let backing := if tail = 0 then backing else
        match kept.get? (size / BackingStore.pageSize) with
        | none => backing
        | some page => (List.range (BackingStore.pageSize - tail)).foldl
            (fun backing offset => backing.write page (tail + offset) 0) backing
      (backing, .known size kept)

end LinuxUser
