import LinuxUser.FileSystem.StorageError

namespace LinuxUser

structure TruncateFacts where
  immutable : Bool
  mayGrow : Bool
  hasAcl : Bool
  removesSetId : Bool

inductive TruncateFailurePoint where
  | unchanged
  | sizeChanged
  | completed
  deriving DecidableEq

end LinuxUser
