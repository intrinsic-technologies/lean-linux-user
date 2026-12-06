import Std

namespace LinuxUser.Syscalls.Files.OpenFlags

def O_ACCMODE : BitVec 32 := 3
def O_RDONLY : BitVec 32 := 0
def O_WRONLY : BitVec 32 := 1
def O_RDWR : BitVec 32 := 2
def O_CREAT : BitVec 32 := 0o100
def O_EXCL : BitVec 32 := 0o200
def O_NOCTTY : BitVec 32 := 0o400
def O_TRUNC : BitVec 32 := 0o1000
def O_APPEND : BitVec 32 := 0o2000
def O_NONBLOCK : BitVec 32 := 0o4000
def O_DSYNC : BitVec 32 := 0o10000
def FASYNC : BitVec 32 := 0o20000
def O_DIRECT : BitVec 32 := 0o40000
def O_LARGEFILE : BitVec 32 := 0o100000
def O_DIRECTORY : BitVec 32 := 0o200000
def O_NOFOLLOW : BitVec 32 := 0o400000
def O_NOATIME : BitVec 32 := 0o1000000
def O_CLOEXEC : BitVec 32 := 0o2000000
def O_SYNC : BitVec 32 := 0o4000000
def O_PATH : BitVec 32 := 0o10000000
def __O_TMPFILE : BitVec 32 := 0o20000000

end OpenFlags
