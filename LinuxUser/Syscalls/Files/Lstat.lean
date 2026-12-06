import LinuxUser.Syscalls.Files.StatResult

namespace LinuxUser.Syscalls.Files.Lstat

def number : BitVec 64 := 6

structure Arguments where
  path : BitVec 64
  buffer : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2⟩

def execute (arguments : Arguments) : SysM (BitVec 64) :=
  StatResult.reportPath arguments.path.toNat arguments.buffer.toNat .withoutFollowing

end LinuxUser.Syscalls.Files.Lstat
