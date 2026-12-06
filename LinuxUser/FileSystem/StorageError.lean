import LinuxUser.Syscalls.Errno

namespace LinuxUser

open Syscalls

inductive StorageError where
  | outOfMemory
  | noSpace
  | quotaExceeded
  | io
  | corruption
  | emergencyReadOnly
  deriving DecidableEq, BEq

namespace StorageError

def toErrno : StorageError → Errno
  | .outOfMemory => .ENOMEM
  | .noSpace => .ENOSPC
  | .quotaExceeded => .EDQUOT
  | .io => .EIO
  | .corruption => .EUCLEAN
  | .emergencyReadOnly => .EROFS

def ofErrno? (error : Errno) : Option StorageError :=
  if error == Errno.ENOMEM then some .outOfMemory
  else if error == Errno.ENOSPC then some .noSpace
  else if error == Errno.EDQUOT then some .quotaExceeded
  else if error == Errno.EIO then some .io
  else if error == Errno.EUCLEAN then some .corruption
  else if error == Errno.EROFS then some .emergencyReadOnly
  else none

def allocates : StorageError → Bool
  | .noSpace | .quotaExceeded => true
  | .outOfMemory | .io | .corruption | .emergencyReadOnly => false

end StorageError

end LinuxUser
