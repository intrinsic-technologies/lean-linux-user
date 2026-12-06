import LinuxUser.Syscalls.Files.At
import LinuxUser.Syscalls.Files.FileInode

namespace LinuxUser.Syscalls.Files.PathInit

inductive LookupStart where
  | directory (file : FileId)
  | failed (error : Errno)
  | gap (reason : String)

def LookupStart.ofDescriptor (kernel : KernelData) (table : FileTable) (descriptor : Nat) :
    LookupStart :=
  match FileInode.DescriptorFile.ofDescriptor kernel table descriptor with
  | .found file =>
    if file.metadata.kind = .directory then .directory file.file else .failed Errno.ENOTDIR
  | .failed error => .failed error
  | .gap reason => .gap reason

def lookupStart (kernel : KernelData) (table : FileTable) (fsContext : FsContext) (dirfd : Int)
    (path : List UInt8) : LookupStart :=
  if (Path.parse path).absolute || dirfd = At.AT_FDCWD then
    .directory fsContext.currentDirectory
  else if dirfd < 0 then .failed Errno.EBADF
  else LookupStart.ofDescriptor kernel table dirfd.toNat

end LinuxUser.Syscalls.Files.PathInit
