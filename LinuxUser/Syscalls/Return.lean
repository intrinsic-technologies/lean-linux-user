import LinuxUser.Task
import LinuxUser.Machine.InitialState

namespace LinuxUser

def SyscallEntry.complete (entry : SyscallEntry) (value : BitVec 64) : Machine.ThreadContext :=
  let context := entry.context.set .rax value
  { context with
    RIP := entry.returnPoint.rip
    RFLAGS := entry.returnPoint.rflags &&& ~~~(0x10000 : BitVec 64)
    CS := Machine.userCodeSegment
    SS := Machine.userStackSegment }

end LinuxUser
