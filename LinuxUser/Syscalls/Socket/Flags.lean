import LinuxUser.Syscalls.Files.OpenFlags

namespace LinuxUser.Syscalls.Socket

def SOCK_TYPE_MASK : BitVec 32 := 0xf
def SOCK_NONBLOCK : BitVec 32 := Files.OpenFlags.O_NONBLOCK
def SOCK_CLOEXEC : BitVec 32 := Files.OpenFlags.O_CLOEXEC

end LinuxUser.Syscalls.Socket
