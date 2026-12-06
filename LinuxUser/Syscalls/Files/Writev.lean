import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.Writev.Targets
import LinuxUser.Syscalls.Files.FileOperations

namespace LinuxUser.Syscalls.Files.Writev

def number : BitVec 64 := 20

structure Arguments where
  descriptor : BitVec 32
  vector : BitVec 64
  count : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  vector := raw.arg2
  count := raw.arg3.setWidth 32

def execute (arguments : Arguments) : SysM Outcome := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let space ← getAddressSpace
  let some descriptor ← descriptorContext? kernel table arguments.descriptor.toNat
    | return .returns Errno.EBADF.result
  let access ← match ← checkWriteVector "writev" descriptor with
    | .error result => return .returns result
    | .ok access => pure access
  FileOperations.writev descriptor space arguments.vector arguments.count access

end LinuxUser.Syscalls.Files.Writev
