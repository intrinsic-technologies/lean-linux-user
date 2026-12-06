import LinuxUser.Syscalls.Files.Open

namespace LinuxUser.Syscalls.Files.Openat

def number : BitVec 64 := 257

structure Arguments where
  dirfd : BitVec 32
  path : BitVec 64
  flags : BitVec 64
  mode : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments where
  dirfd := raw.arg1.setWidth 32
  path := raw.arg2
  flags := raw.arg3
  mode := raw.arg4

def Arguments.toRequest (arguments : Arguments) : Open.Request :=
  Open.Request.build arguments.dirfd.toInt arguments.path arguments.flags arguments.mode

def execute (arguments : Arguments) : SysM (BitVec 64) :=
  arguments.toRequest.execute

end LinuxUser.Syscalls.Files.Openat
