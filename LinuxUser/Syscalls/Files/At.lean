import Std

namespace LinuxUser.Syscalls.Files.At

def AT_FDCWD : Int := -100
def AT_SYMLINK_NOFOLLOW : BitVec 32 := 0x100
def AT_NO_AUTOMOUNT : BitVec 32 := 0x800
def AT_EMPTY_PATH : BitVec 32 := 0x1000
def AT_STATX_SYNC_TYPE : BitVec 32 := 0x6000

end LinuxUser.Syscalls.Files.At
