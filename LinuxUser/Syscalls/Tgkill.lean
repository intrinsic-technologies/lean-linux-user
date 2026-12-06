import LinuxUser.Syscalls.Tkill

namespace LinuxUser.Syscalls.Tgkill

def number : BitVec 64 := 234

structure Arguments where
  group : BitVec 32
  tid : BitVec 32
  signal : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32, raw.arg3.setWidth 32⟩

def execute (arguments : Arguments) : SysM Outcome := do
  if arguments.group.toInt ≤ 0 then return .returns Errno.EINVAL.result
  Tkill.sendSpecific (some arguments.group) ⟨arguments.tid, arguments.signal⟩

end LinuxUser.Syscalls.Tgkill
