import LinuxUser.Syscalls.Errno

namespace LinuxUser.Syscalls.Files

inductive LookupStorageError where
  | io
  | corruption
  | badChecksum

namespace LookupStorageError

def toErrno : LookupStorageError → Errno
  | .io => .EIO
  | .corruption => .EUCLEAN
  | .badChecksum => .EBADMSG

def ofErrno? (error : Errno) : Option LookupStorageError :=
  if error == Errno.EIO then some .io
  else if error == Errno.EUCLEAN then some .corruption
  else if error == Errno.EBADMSG then some .badChecksum
  else none

end LookupStorageError

end LinuxUser.Syscalls.Files
