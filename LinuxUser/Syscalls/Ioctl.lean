import LinuxUser.FileSystem.Resolve
import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.FileOperations

namespace LinuxUser.Syscalls.Ioctl

def number : BitVec 64 := 16

structure Arguments where
  descriptor : BitVec 32
  request : BitVec 32
  argument : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := {
  descriptor := raw.arg1.setWidth 32
  request := raw.arg2.setWidth 32
  argument := raw.arg3 }

def execute (arguments : Arguments) : SysM Outcome := do
  let request := arguments.request.setWidth 64
  let kernel := (← get).kernel
  let table ← getFileTable
  let some descriptor ← Files.descriptorContext? kernel table arguments.descriptor.toNat
    | return .returns Errno.EBADF.result
  Files.FileOperations.ioctl descriptor request arguments.argument

end LinuxUser.Syscalls.Ioctl
