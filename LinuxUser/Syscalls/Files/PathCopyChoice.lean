import LinuxUser.Syscalls.Files.PathCopy
import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Files.CopyPathAllocation

def toAnswers : CopyPathAllocation → List Answer
  | .available => []
  | .outOfMemory => [.error Errno.ENOMEM]

def read : SysM CopyPathAllocation := do
  match ← peekError? with
  | some error =>
    if error = Errno.ENOMEM then
      let _ ← readAnswer
      return .outOfMemory
    else return .available
  | _ => return .available

end LinuxUser.Syscalls.Files.CopyPathAllocation

namespace LinuxUser.Syscalls.Files

def readPathCopyFault : SysM Bool :=
  readIfNext (.error Errno.EFAULT)

end LinuxUser.Syscalls.Files
