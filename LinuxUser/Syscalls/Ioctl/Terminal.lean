namespace LinuxUser.Syscalls.Ioctl

def TCGETS : BitVec 64 := 0x5401
def TCSETS : BitVec 64 := 0x5402
def TIOCGWINSZ : BitVec 64 := 0x5413
def TCGETS2 : BitVec 64 := 0x802c542a

def isTerminalQuery (request : BitVec 64) : Bool :=
  request == TIOCGWINSZ || request == TCGETS || request == TCGETS2

end LinuxUser.Syscalls.Ioctl
