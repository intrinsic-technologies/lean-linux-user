namespace LinuxUser

inductive TransferSupport where
  | present
  | absent
  | unmodeled
  deriving DecidableEq

end LinuxUser
