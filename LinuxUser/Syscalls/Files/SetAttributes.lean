import LinuxUser.Syscalls.Files.FileInode
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.LookupStorageError
import LinuxUser.FileSystem.Implementation

namespace LinuxUser.Syscalls.Files.SetAttributes

def descriptorFile (call : String) (descriptor : BitVec 32) :
    SysM (Option (FileId × FileMetadata)) := do
  let some (_, openFile) ← openDescription? descriptor | return none
  return some (← FileInode.attributesFile call (← get).kernel openFile.target)

inductive Request where
  | mode (mode : BitVec 32)
  | owner (owner : Option UserId) (group : Option GroupId)
  | times (touch : Bool)

structure Change where
  owner : UserId
  group : GroupId
  mode : Option (BitVec 32)

namespace Change

def changesIds (change : Change) (metadata : FileMetadata) : Bool :=
  change.owner != metadata.owner || change.group != metadata.group

def storeIds (change : Change) (metadata : FileMetadata) : FileMetadata :=
  { metadata with owner := change.owner, group := change.group }

def store (change : Change) (metadata : FileMetadata) : FileMetadata :=
  { change.storeIds metadata with mode := change.mode.getD metadata.mode }

end Change

namespace Request

def ownerChangeRemoves (metadata : FileMetadata) (credentials : Credentials) : BitVec 32 :=
  if metadata.kind == .directory then 0
  else FileMode.S_ISUID |||
    (if metadata.mode &&& FileMode.S_IXGRP != 0 || !credentials.inGroupOrCapable metadata.group
      then FileMode.S_ISGID else 0)

def change (request : Request) (metadata : FileMetadata) (credentials : Credentials) : Change :=
  let keepSetGroupId (group : GroupId) (mode : BitVec 32) : BitVec 32 :=
    if credentials.inGroupOrCapable group then mode else mode &&& ~~~FileMode.S_ISGID
  match request with
  | .mode bits =>
    { owner := metadata.owner, group := metadata.group
      mode := some (keepSetGroupId metadata.group (bits &&& FileMode.S_IALLUGO)) }
  | .owner user group =>
    let removed := ownerChangeRemoves metadata credentials
    let newGroup := group.getD metadata.group
    { owner := user.getD metadata.owner, group := newGroup
      mode := if metadata.mode &&& removed == 0 then none
        else some (keepSetGroupId newGroup (metadata.mode &&& ~~~removed)) }
  | .times _ => { owner := metadata.owner, group := metadata.group, mode := none }

def refused (request : Request) (fileSystem : FileSystemImplementation) (metadata : FileMetadata)
    (credentials : Credentials) : Bool :=
  let stored := request.change metadata credentials
  let owns := credentials.fsuid == metadata.owner
  let idsRefused := match request with
    | .owner user group =>
      !credentials.capabilities.chown &&
        (user.any (fun user => !(owns && user == metadata.owner)) ||
          group.any fun group => !(owns && (group == metadata.group || credentials.inGroup group)))
    | .mode _ | .times _ => false
  let needsOwner := stored.mode.isSome || request matches .times false
  let sealRefused := fileSystem.refusesExecSealModeChange && metadata.seals.holdsAny FileSeals.F_SEAL_EXEC &&
    stored.mode.any fun bits => (metadata.mode ^^^ bits) &&& FileMode.S_IXUGO != 0
  idsRefused || (needsOwner && !credentials.ownerOrCapable metadata) || sealRefused

end Request

inductive Stage where
  | unchanged
  | idsStored
  | completed
  deriving DecidableEq

namespace Stage

def toAnswers : Stage → List Answer
  | .unchanged => [.flag false, .flag false]
  | .idsStored => [.flag true, .flag false]
  | .completed => [.flag true, .flag true]

def read : SysM Stage := do
  match ← readAnswer, ← readAnswer with
  | .flag false, .flag false => return .unchanged
  | .flag true, .flag false => return .idsStored
  | .flag true, .flag true => return .completed
  | _, _ => throw (.input .invalid)

end Stage

inductive Choice where
  | completes
  | failed (error : Errno) (stage : Stage)
  deriving DecidableEq

namespace Choice

def toAnswers : Choice → List Answer
  | .completes => []
  | .failed error stage => .error error :: stage.toAnswers

def acceptsError (error : Errno) : Bool :=
  (StorageError.ofErrno? error).isSome || error == Errno.EBADMSG || error == Errno.EINVAL

def read : SysM Choice := do
  if ← noAnswerLeft then return .completes
  let .error error ← readAnswer | throw (.input .invalid)
  unless acceptsError error do throw (.input .invalid)
  return .failed error (← Stage.read)

def isEmergency (fileSystem : FileSystemImplementation) : Choice → Bool
  | .failed error .unchanged => fileSystem.setattrStorageErrors && (error == Errno.EIO || error == Errno.EROFS)
  | _ => false

def allowedFor (fileSystem : FileSystemImplementation) (metadata : FileMetadata) (change : Change) :
    Choice → Bool
  | .completes => true
  | .failed error .unchanged =>
    change.changesIds metadata &&
      if fileSystem.setattrStorageErrors then (StorageError.ofErrno? error).isSome
      else error == Errno.ENOMEM || error == Errno.EDQUOT
  | .failed error .idsStored =>
    change.changesIds metadata && fileSystem.setattrStorageErrors &&
      (StorageError.ofErrno? error).any fun storage => !storage.allocates
  | .failed error .completed =>
    change.mode.isSome &&
      if fileSystem.setattrStorageErrors then
        error == Errno.ENOMEM || (LookupStorageError.ofErrno? error).isSome ||
          (metadata.hasAcl && acceptsError error)
      else metadata.hasAcl && error == Errno.ENOMEM

end Choice

def setMetadata (kernel : KernelData) (file : FileId) (metadata : FileMetadata) : KernelData :=
  { kernel with fileSystem := { kernel.fileSystem with
      metadata := kernel.fileSystem.metadata.insert file metadata } }

def notifyChange (call : String) (file : FileId) (metadata : FileMetadata) (request : Request) :
    SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let credentials := (← getCurrentTask).credentials
  if metadata.readOnlyMount then return Errno.EROFS.result
  if request matches .owner _ _ then
    kernel.hostFacts.fileIdentitiesMapped.requireHolds (.fileIdentities call)
  match request with
  | .owner none none =>
    if metadata.immutable || metadata.appendOnly then
      throw (.gap s!"{call} of neither owner nor group on an immutable or append-only file")
  | .times true => if metadata.immutable then return Errno.EPERM.result
  | .mode _ | .owner _ _ | .times false =>
    if metadata.immutable || metadata.appendOnly then return Errno.EPERM.result
  kernel.hostFacts.fileIdentitiesMapped.requireHolds (.fileIdentities call)
  if request matches .times true && !credentials.ownerOrCapable metadata then
    match checkPermission metadata credentials { write := true } with
    | .permitted => pure ()
    | .denied => return Errno.EACCES.result
    | .unmodeledAcl => throw (.gap s!"{call} write permission depends on an ACL")
  let fileSystem ← match checkedImplementation call metadata with
    | .error reason => throw (.gap reason)
    | .ok fileSystem => pure fileSystem
  let choice ← Choice.read
  if let .failed error _ := choice then
    if choice.isEmergency fileSystem then return error.result
  if request.refused fileSystem metadata credentials then
    if choice != .completes then throw (.input .invalid)
    return Errno.EPERM.result
  let change := request.change metadata credentials
  unless choice.allowedFor fileSystem metadata change do throw (.input .invalid)
  match choice with
  | .completes | .failed _ .completed => setKernel (setMetadata kernel file (change.store metadata))
  | .failed _ .idsStored => setKernel (setMetadata kernel file (change.storeIds metadata))
  | .failed _ .unchanged => pure ()
  match choice with
  | .completes => return 0
  | .failed error _ => return error.result

end LinuxUser.Syscalls.Files.SetAttributes
