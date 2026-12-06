import LinuxUser.FileSystem.Permission
import LinuxUser.FileSystem.State
import LinuxUser.FileSystem.FsContext
import LinuxUser.Syscalls.Files.PathCopy

namespace LinuxUser

def nameMax : Nat := 255

def maxSymlinks : Nat := 40

structure Path where
  absolute : Bool
  components : List (List UInt8)
  trailingSlash : Bool

namespace Path

def separator : UInt8 := 47

def root : List UInt8 := [separator]

def dot : List UInt8 := [46]

def dotDot : List UInt8 := [46, 46]

def parse (bytes : List UInt8) : Path :=
  { absolute := bytes.head? == some separator
    components := (bytes.splitOn separator).filter (· ≠ [])
    trailingSlash := bytes.getLast? == some separator }

end Path

inductive FinalComponentPolicy where
  | follow
  | withoutFollowing
  | rejectSymlink
  | createFollowing
  | createWithoutFollowing
  | createExclusive
  deriving DecidableEq

namespace FinalComponentPolicy

def allowsAbsent : FinalComponentPolicy → Bool
  | .follow | .withoutFollowing | .rejectSymlink => false
  | .createFollowing | .createWithoutFollowing | .createExclusive => true

def followsSymlink : FinalComponentPolicy → Bool
  | .follow | .createFollowing => true
  | .withoutFollowing | .rejectSymlink | .createWithoutFollowing | .createExclusive => false

def returnsSymlink : FinalComponentPolicy → Bool
  | .withoutFollowing | .createWithoutFollowing | .createExclusive => true
  | .follow | .rejectSymlink | .createFollowing => false

def checksProtectedRegular : FinalComponentPolicy → Bool
  | .createFollowing | .createWithoutFollowing => true
  | .follow | .withoutFollowing | .rejectSymlink | .createExclusive => false

end FinalComponentPolicy

inductive ResolveError where
  | notFound
  | notDirectory
  | isDirectory
  | symlinkLoop
  | nameTooLong
  | accessDenied

def ResolveError.toErrno : ResolveError → Syscalls.Errno
  | .notFound => .ENOENT
  | .notDirectory => .ENOTDIR
  | .isDirectory => .EISDIR
  | .symlinkLoop => .ELOOP
  | .nameTooLong => .ENAMETOOLONG
  | .accessDenied => .EACCES

inductive ResolveGap where
  | unknownDirectory
  | unknownEntry
  | unknownMetadata
  | unknownDirectoryFileSystem
  | unsupportedDirectoryFileSystem
  | unknownEncryption
  | mountCrossing
  | unmodeledAcl
  | invalidSymlink
  | protectedSymlink
  | protectedRegular
  | encryptedDirectory

inductive ResolveResult where
  | found (file : FileId) (metadata : FileMetadata)
  | absent (parent : FileId) (name : List UInt8)
  | error (error : ResolveError)
  | gap (reason : ResolveGap)

namespace FileSystem

def root? (files : FileSystem) : Option FileId :=
  (files.directories.toList.find? fun (file, directory) => directory.parent == file).map (·.1)

def fileAt? (files : FileSystem) (path : String) : Option FileId := do
  (Path.parse path.toUTF8.toList).components.foldlM (init := ← files.root?) fun directory name => do
    let .known file ← (← files.directories.get? directory).entries.get? name | none
    return file

def links (files : FileSystem) (file : FileId) : List (FileId × List UInt8) :=
  files.directories.toList.flatMap fun (directory, contents) =>
    contents.entries.toList.filterMap fun (name, entry) =>
      match entry with
      | .known target => if target == file then some (directory, name) else none
      | .unknown | .absent => none

private def pathAbove (files : FileSystem) (root current : FileId) (suffix : List UInt8) :
    Nat → Option (List UInt8)
  | 0 => none
  | fuel + 1 =>
    if current == root then some (if suffix.isEmpty then Path.root else suffix) else do
      let directory ← files.directories.get? current
      let [(parent, name)] := files.links current | none
      guard (parent == directory.parent)
      pathAbove files root parent (Path.separator :: name ++ suffix) fuel

def directoryPath? (files : FileSystem) (directory : FileId) : Option (List UInt8) := do
  pathAbove files (← files.root?) directory [] files.directories.size

private def searchableDirectory (files : FileSystem) (credentials : Credentials)
    (current : FileId) : Except ResolveResult (Directory × FileMetadata) :=
  match files.directories.get? current, files.metadata.get? current with
  | none, _ => .error (.gap .unknownDirectory)
  | _, none => .error (.gap .unknownMetadata)
  | some directory, some metadata =>
    match metadata.kind with
    | .regular | .symbolicLink _ | .device _ => .error (.error .notDirectory)
    | .directory =>
      match metadata.fileSystemType with
      | none => .error (.gap .unknownDirectoryFileSystem)
      | some type =>
        if !type.properties.resolvesNames then .error (.gap .unsupportedDirectoryFileSystem) else
        match metadata.encrypted with
        | none => .error (.gap .unknownEncryption)
        | some true => .error (.gap .encryptedDirectory)
        | some false =>
          match checkSearchPermission metadata credentials with
          | .unmodeledAcl => .error (.gap .unmodeledAcl)
          | .denied => .error (.error .accessDenied)
          | .permitted => .ok (directory, metadata)

private def parentDirectory (files : FileSystem) (currentMetadata : FileMetadata)
    (directory : Directory) : Except ResolveResult FileId :=
  if currentMetadata.mountPoint then .error (.gap .mountCrossing) else
  match files.metadata.get? directory.parent with
  | none => .error (.gap .unknownMetadata)
  | some parentMetadata =>
    if parentMetadata.mountPoint && !parentMetadata.entersMount then .error (.gap .mountCrossing)
    else .ok directory.parent

private def finalResult (files : FileSystem) (current : FileId)
    (directoryOnly : Bool) : ResolveResult :=
  match files.metadata.get? current with
  | none => .gap .unknownMetadata
  | some metadata =>
    match metadata.kind with
    | .directory => .found current metadata
    | .regular | .symbolicLink _ | .device _ =>
      if directoryOnly then .error .notDirectory else .found current metadata

private def walk (files : FileSystem) (credentials : Credentials)
    (policy : FinalComponentPolicy) (remainingSymlinks : Nat) (current : FileId)
    (components : List (List UInt8)) (directoryOnly : Bool) : ResolveResult :=
  match components with
  | [] => finalResult files current directoryOnly
  | component :: rest =>
    match searchableDirectory files credentials current with
    | .error result => result
    | .ok (directory, currentMetadata) =>
      if component = Path.dot then
        walk files credentials policy remainingSymlinks current rest directoryOnly
      else if component = Path.dotDot then
        match parentDirectory files currentMetadata directory with
        | .error result => result
        | .ok parent => walk files credentials policy remainingSymlinks parent rest directoryOnly
      else if rest.isEmpty && directoryOnly && policy.allowsAbsent then .error .isDirectory
      else if component.length > nameMax then .error .nameTooLong
      else
        let missing : ResolveResult :=
          if rest.isEmpty && (!directoryOnly || policy.allowsAbsent) then
            .absent current component
          else .error .notFound
        match directory.entries.get? component with
        | none => if directory.complete then missing else .gap .unknownEntry
        | some .absent => missing
        | some .unknown => .gap .unknownMetadata
        | some (.known file) =>
          match files.metadata.get? file with
          | none => .gap .unknownMetadata
          | some metadata =>
            if metadata.mountPoint && !metadata.entersMount then .gap .mountCrossing else
            if rest.isEmpty && policy.checksProtectedRegular && metadata.kind == .regular &&
                currentMetadata.mode &&& FileMode.S_ISVTX != 0 &&
                currentMetadata.mode &&& (FileMode.S_IWGRP ||| FileMode.S_IWOTH) != 0 &&
                metadata.owner != credentials.fsuid &&
                metadata.owner != currentMetadata.owner then
              .gap .protectedRegular
            else
            match metadata.kind with
            | .symbolicLink target =>
              let mustFollow := !rest.isEmpty || directoryOnly || policy.followsSymlink
              if !mustFollow then
                if policy.returnsSymlink then .found file metadata else .error .symlinkLoop
              else if currentMetadata.mode &&& (FileMode.S_ISVTX ||| FileMode.S_IWOTH) ==
                  (FileMode.S_ISVTX ||| FileMode.S_IWOTH) &&
                  metadata.owner != credentials.fsuid &&
                  metadata.owner != currentMetadata.owner then
                .gap .protectedSymlink
              else if target.isEmpty || target.contains 0 then .gap .invalidSymlink
              else
                match remainingSymlinks with
                | 0 => .error .symlinkLoop
                | remaining + 1 =>
                  let path := Path.parse target
                  let nextComponents := path.components ++ rest
                  let start := if path.absolute then files.root? else some current
                  match start with
                  | none => .gap .unknownDirectory
                  | some start =>
                    walk files credentials policy remaining start nextComponents
                      (directoryOnly || (rest.isEmpty && path.trailingSlash))
            | .directory =>
              walk files credentials policy remainingSymlinks file rest directoryOnly
            | .regular | .device _ =>
              if rest.isEmpty then
                if directoryOnly then .error .notDirectory else .found file metadata
              else .error .notDirectory
termination_by (remainingSymlinks, components.length)

def resolveFrom (files : FileSystem) (startDirectory : FileId) (credentials : Credentials)
    (bytes : List UInt8)
    (policy : FinalComponentPolicy) : ResolveResult :=
  if bytes.isEmpty then .error .notFound
  else if bytes.contains 0 then .gap .invalidSymlink
  else if bytes.length + 1 > Syscalls.Files.pathMax then .error .nameTooLong
  else
    let path := Path.parse bytes
    let start := if path.absolute then files.root? else some startDirectory
    match start with
    | none => .gap .unknownDirectory
    | some start =>
      files.walk credentials policy maxSymlinks start path.components path.trailingSlash

def resolve (files : FileSystem) (context : FsContext) (credentials : Credentials)
    (bytes : List UInt8)
    (policy : FinalComponentPolicy) : ResolveResult :=
  files.resolveFrom context.currentDirectory credentials bytes policy

end FileSystem

end LinuxUser
