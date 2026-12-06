import LinuxUser.FileSystem.Implementation

namespace LinuxUser.FileSystemImplementation.Ext4

def truncateFailureAllowed (facts : TruncateFacts) (error : StorageError)
    (point : TruncateFailurePoint) : Bool :=
  if facts.immutable then
    point == .unchanged && (error == .io || error == .emergencyReadOnly)
  else match point with
    | .unchanged => !error.allocates || facts.mayGrow
    | .sizeChanged => !error.allocates
    | .completed => facts.removesSetId

end LinuxUser.FileSystemImplementation.Ext4

namespace LinuxUser

open Syscalls in
def FileSystemImplementation.ext4 : FileSystemImplementation where
  name := "ext4"
  journalErrors := true
  openCallbackErrors := [Errno.EIO, Errno.EROFS, Errno.ENOMEM, Errno.EUCLEAN, Errno.ENAMETOOLONG]
  quotaChecksumErrors := true
  syncErrors := true
  takesSeals := false
  refusesExecSealModeChange := false
  setattrStorageErrors := true
  refusesImmutable := true
  buffersDirectIo := false
  truncateBusyOrTooLarge := true
  allocateCallbackFails := true
  refusesMapSyncWithoutDax := true
  truncateFailureAllowed := FileSystemImplementation.Ext4.truncateFailureAllowed

end LinuxUser
