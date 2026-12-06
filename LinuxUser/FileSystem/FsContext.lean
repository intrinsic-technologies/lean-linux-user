import LinuxUser.FileSystem.FileMetadata

namespace LinuxUser

structure FsContext where
  umask : BitVec 32
  currentDirectory : FileId
  deriving DecidableEq, BEq

namespace FsContext

def empty : FsContext where
  umask := 0
  currentDirectory := 0

instance : Inhabited FsContext := ⟨empty⟩

end FsContext

end LinuxUser
