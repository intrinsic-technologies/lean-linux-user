import LinuxUser.Syscalls.Exit

namespace LinuxUser.Syscalls.ExitGroup

def number : BitVec 64 := 231

def execute := Exit.group

end LinuxUser.Syscalls.ExitGroup
