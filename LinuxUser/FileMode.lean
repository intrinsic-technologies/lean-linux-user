namespace LinuxUser.FileMode

def S_IFMT : BitVec 32 := 0o170000
def S_IFLNK : BitVec 32 := 0o120000
def S_IFREG : BitVec 32 := 0o100000
def S_IFDIR : BitVec 32 := 0o040000
def S_IFBLK : BitVec 32 := 0o060000
def S_IFCHR : BitVec 32 := 0o020000
def S_IFIFO : BitVec 32 := 0o010000
def S_ISUID : BitVec 32 := 0o4000
def S_ISGID : BitVec 32 := 0o2000
def S_ISVTX : BitVec 32 := 0o1000
def S_IRWXG : BitVec 32 := 0o0070
def S_IWGRP : BitVec 32 := 0o0020
def S_IWOTH : BitVec 32 := 0o0002
def S_IXGRP : BitVec 32 := 0o0010
def S_IXUGO : BitVec 32 := 0o0111
def S_IRWXUGO : BitVec 32 := 0o0777
def S_IALLUGO : BitVec 32 := 0o7777

end LinuxUser.FileMode
