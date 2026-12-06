import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.Readv.Targets
import LinuxUser.Syscalls.Files.FileOperations

namespace LinuxUser.Syscalls.Files.Readv

def number : BitVec 64 := 19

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
  if let .error result ← checkReadVector "readv" descriptor then return .returns result
  FileOperations.readv descriptor space arguments.vector arguments.count

end LinuxUser.Syscalls.Files.Readv
