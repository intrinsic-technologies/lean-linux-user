namespace LinuxUser

inductive InodeKind where
  | file
  | characterDevice
  | anonymous
  | fifo
  | socket
  deriving DecidableEq

end LinuxUser
