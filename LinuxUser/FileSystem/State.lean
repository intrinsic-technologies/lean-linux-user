import LinuxUser.FileSystem.FileMetadata
import LinuxUser.BackingStore
import Std.Data.HashSet
import Std.Data.TreeMap

namespace LinuxUser

inductive DirectoryEntry where
  | known (file : FileId)
  | unknown
  | absent

structure Directory where
  parent : FileId
  entries : Std.TreeMap (List UInt8) DirectoryEntry compare
  complete : Bool := true

inductive FileContents where
  | known (size : Nat) (pages : Std.TreeMap Nat BackingStore.PageId compare)
  | unknown (size : Option Nat)

namespace FileContents

def size? : FileContents → Option Nat
  | .known size _ => some size
  | .unknown size => size

def pages : FileContents → List BackingStore.PageId
  | .known _ pages => pages.toList.map (·.2)
  | .unknown _ => []

def byte (pages : Std.TreeMap Nat BackingStore.PageId compare) (backing : BackingStore)
    (position : Nat) : UInt8 :=
  match pages.get? (position / BackingStore.pageSize) with
  | none => 0
  | some page => backing.read page (position % BackingStore.pageSize)

def read (contents : FileContents) (backing : BackingStore) (offset count : Nat) :
    Option (List UInt8) :=
  match contents with
  | .unknown size =>
    if size.any fun size => min count (size - offset) = 0 then some [] else none
  | .known size pages =>
    some <| (List.range (min count (size - offset))).map fun index =>
      byte pages backing (offset + index)

end FileContents

structure FileSystem where
  nextFile : FileId
  directories : Std.TreeMap FileId Directory compare
  metadata : Std.TreeMap FileId FileMetadata compare
  contents : Std.TreeMap FileId FileContents compare

namespace FileSystem

def empty : FileSystem where
  nextFile := 0
  directories := {}
  metadata := {}
  contents := {}

instance : Inhabited FileSystem := ⟨empty⟩

def pages (files : FileSystem) : List BackingStore.PageId :=
  files.contents.toList.flatMap fun (_, contents) => contents.pages

def isDeviceNode (files : FileSystem) (file : FileId) : Bool :=
  (files.metadata.get? file).any (·.kind.specialDevice?.isSome)

def deviceNumbersValid (files : FileSystem) : Bool :=
  files.metadata.toList.all fun (_, metadata) => match metadata.kind with
    | .device (.known _ number) => number.valid
    | .regular | .directory | .symbolicLink _ | .device .unknown => true

def fileIdsInUse (files : FileSystem) : Std.HashSet FileId :=
  let used := files.directories.foldl (init := {}) fun used id directory =>
    let used := (used.insert id).insert directory.parent
    directory.entries.foldl (init := used) fun used _ entry =>
      match entry with
      | .known target => used.insert target
      | .unknown | .absent => used
  let used := files.metadata.foldl (init := used) fun used id _ => used.insert id
  files.contents.foldl (init := used) fun used id _ => used.insert id

def fileIdInUse (files : FileSystem) (file : FileId) : Bool :=
  files.fileIdsInUse.contains file

def freshFile (files : FileSystem) : FileId :=
  let used := files.fileIdsInUse
  go used used.size files.nextFile
where
  go (used : Std.HashSet FileId) : Nat → FileId → FileId
    | 0, file => file
    | fuel + 1, file => if used.contains file then go used fuel (file + 1) else file

end FileSystem

end LinuxUser
