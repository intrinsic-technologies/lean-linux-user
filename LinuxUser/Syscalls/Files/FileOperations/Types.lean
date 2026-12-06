import LinuxUser.Syscalls.Monad
import LinuxUser.Driver

namespace LinuxUser.Syscalls.Files.FileOperations

inductive PollReadiness where
  | determined (revents : BitVec 16)
  | chosen (filter : BitVec 16)

def PollReadiness.isChosen : PollReadiness → Bool
  | .chosen _ => true
  | .determined _ => false

inductive SeekRoute where
  | file
  | method (llseek : SysM Nat)
  | error (error : Errno)
  | gap (reason : String)

inductive MappingRoute where
  | file (file : FileId)
  | method (map : MappingRequest → SysM (Option DriverMapping))
  | gap (reason : String)

end LinuxUser.Syscalls.Files.FileOperations
