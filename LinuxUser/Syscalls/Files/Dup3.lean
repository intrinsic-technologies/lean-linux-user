import LinuxUser.Syscalls.Files.DescriptorReplacement

namespace LinuxUser.Syscalls.Files.Dup3

def number : BitVec 64 := 292

structure Arguments where
  oldDescriptor : BitVec 32
  newDescriptor : BitVec 32
  flags : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  oldDescriptor := raw.arg1.setWidth 32
  newDescriptor := raw.arg2.setWidth 32
  flags := raw.arg3.setWidth 32

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.flags &&& ~~~OpenFlags.O_CLOEXEC != 0 then return Errno.EINVAL.result
  if arguments.oldDescriptor = arguments.newDescriptor then return Errno.EINVAL.result
  DescriptorReplacement.execute arguments.oldDescriptor.toNat
    arguments.newDescriptor.toNat
    (arguments.flags &&& OpenFlags.O_CLOEXEC != 0)

end LinuxUser.Syscalls.Files.Dup3
