import LinuxUser.FileSystem.Truncate
import LinuxUser.Syscalls.Errno

namespace LinuxUser

structure FileSystemImplementation where
  name : String
  journalErrors : Bool
  openCallbackErrors : List Syscalls.Errno
  quotaChecksumErrors : Bool
  syncErrors : Bool
  takesSeals : Bool
  refusesExecSealModeChange : Bool
  setattrStorageErrors : Bool
  refusesImmutable : Bool
  buffersDirectIo : Bool
  truncateBusyOrTooLarge : Bool
  allocateCallbackFails : Bool
  refusesMapSyncWithoutDax : Bool
  truncateFailureAllowed : TruncateFacts → StorageError → TruncateFailurePoint → Bool

end LinuxUser
