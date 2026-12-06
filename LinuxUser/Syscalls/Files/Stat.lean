import LinuxUser.Syscalls.Files.StatResult

namespace LinuxUser.Syscalls.Files.Stat

def number : BitVec 64 := 4

structure Arguments where
  path : BitVec 64
  buffer : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2⟩

def execute (arguments : Arguments) : SysM (BitVec 64) :=
  StatResult.reportPath arguments.path.toNat arguments.buffer.toNat .follow

end LinuxUser.Syscalls.Files.Stat
