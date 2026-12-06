import LinuxUser.FileSystem.Implementation

namespace LinuxUser.FileSystemImplementation.Shmem

def truncateFailureAllowed (facts : TruncateFacts) (error : StorageError)
    (point : TruncateFailurePoint) : Bool :=
  point == .completed && error == .outOfMemory && facts.hasAcl && facts.removesSetId

end LinuxUser.FileSystemImplementation.Shmem

namespace LinuxUser

def FileSystemImplementation.shmem : FileSystemImplementation where
  name := "shmem"
  journalErrors := false
  openCallbackErrors := []
  quotaChecksumErrors := false
  syncErrors := false
  takesSeals := true
  refusesExecSealModeChange := true
  setattrStorageErrors := false
  refusesImmutable := false
  buffersDirectIo := true
  truncateBusyOrTooLarge := false
  allocateCallbackFails := false
  refusesMapSyncWithoutDax := false
  truncateFailureAllowed := FileSystemImplementation.Shmem.truncateFailureAllowed

end LinuxUser
