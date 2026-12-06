import LinuxUser.FileMode
import LinuxUser.Credentials

namespace LinuxUser

structure AccessRequest where
  read : Bool := false
  write : Bool := false
  execute : Bool := false

def Credentials.inGroup (credentials : Credentials) (group : GroupId) : Bool :=
  credentials.fsgid == group || credentials.supplementaryGroups.contains group

def Credentials.inGroupOrCapable (credentials : Credentials) (group : GroupId) : Bool :=
  credentials.inGroup group || credentials.capabilities.fsetid

def Credentials.ownerOrCapable (credentials : Credentials) (metadata : FileMetadata) : Bool :=
  credentials.fsuid == metadata.owner || credentials.capabilities.fowner

def FileMetadata.permissionBits (metadata : FileMetadata) (credentials : Credentials) : Nat :=
  if credentials.fsuid = metadata.owner then
    metadata.mode.toNat / 0o100 % 8
  else if credentials.fsgid = metadata.group ∨
      metadata.group ∈ credentials.supplementaryGroups then
    metadata.mode.toNat / 0o10 % 8
  else
    metadata.mode.toNat % 8

def AccessRequest.bits (request : AccessRequest) : Nat :=
  (if request.read then 4 else 0) +
    (if request.write then 2 else 0) +
    (if request.execute then 1 else 0)

def permittedByMode (metadata : FileMetadata) (credentials : Credentials)
    (request : AccessRequest) : Bool :=
  let modePermits := metadata.permissionBits credentials &&& request.bits = request.bits
  let capabilityPermits :=
    match metadata.kind with
    | .directory =>
      (!request.write && credentials.capabilities.dacReadSearch) ||
        credentials.capabilities.dacOverride
    | .regular | .symbolicLink _ | .device _ =>
      (request.read && !request.write && !request.execute &&
          credentials.capabilities.dacReadSearch) ||
        ((!request.execute || metadata.mode &&& FileMode.S_IXUGO != 0) &&
          credentials.capabilities.dacOverride)
  modePermits || capabilityPermits

def PermittedByMode (metadata : FileMetadata) (credentials : Credentials)
    (request : AccessRequest) : Prop :=
  permittedByMode metadata credentials request = true

inductive PermissionResult where
  | permitted
  | denied
  | unmodeledAcl

def checkPermission (metadata : FileMetadata) (credentials : Credentials)
    (request : AccessRequest) : PermissionResult :=
  if metadata.hasAcl && credentials.fsuid != metadata.owner &&
      metadata.mode &&& FileMode.S_IRWXG != 0 then .unmodeledAcl
  else if permittedByMode metadata credentials request then .permitted
  else .denied

def checkSearchPermission (metadata : FileMetadata)
    (credentials : Credentials) : PermissionResult :=
  checkPermission metadata credentials { execute := true }

def creationGroup (parent : FileMetadata) (credentials : Credentials) : GroupId :=
  if parent.mode &&& FileMode.S_ISGID != 0 then parent.group else credentials.fsgid

def applyUmask (requested umask : BitVec 32) : BitVec 32 :=
  requested &&& ~~~umask &&& FileMode.S_IALLUGO

def creationMode (parent : FileMetadata) (credentials : Credentials)
    (requested umask : BitVec 32) : BitVec 32 :=
  let requested := requested &&& FileMode.S_IALLUGO
  let stripSetgid := requested &&& (FileMode.S_ISGID ||| FileMode.S_IXGRP) ==
      (FileMode.S_ISGID ||| FileMode.S_IXGRP) &&
    parent.mode &&& FileMode.S_ISGID != 0 &&
    !credentials.inGroupOrCapable parent.group
  let prepared := if stripSetgid then
    requested &&& ~~~FileMode.S_ISGID else requested
  applyUmask prepared umask

end LinuxUser
