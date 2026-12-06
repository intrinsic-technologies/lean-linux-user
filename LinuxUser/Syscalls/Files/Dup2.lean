import LinuxUser.Syscalls.Files.DescriptorReplacement

namespace LinuxUser.Syscalls.Files.Dup2

def number : BitVec 64 := 33

structure Arguments where
  oldDescriptor : BitVec 32
  newDescriptor : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  oldDescriptor := raw.arg1.setWidth 32
  newDescriptor := raw.arg2.setWidth 32

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.oldDescriptor = arguments.newDescriptor then
    let kernel := (← get).kernel
    let table ← getFileTable
    let some _ ← descriptorContext? kernel table arguments.oldDescriptor.toNat
      | return Errno.EBADF.result
    return arguments.oldDescriptor.signExtend 64
  DescriptorReplacement.execute arguments.oldDescriptor.toNat
    arguments.newDescriptor.toNat false

end LinuxUser.Syscalls.Files.Dup2
