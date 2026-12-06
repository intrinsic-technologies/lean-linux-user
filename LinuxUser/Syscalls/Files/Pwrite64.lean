import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.Pwrite64.Targets
import LinuxUser.Syscalls.Files.FileOperations

namespace LinuxUser.Syscalls.Files.Pwrite64

def number : BitVec 64 := 18

structure Arguments where
  descriptor : BitVec 32
  buffer : BitVec 64
  count : BitVec 64
  offset : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  buffer := raw.arg2
  count := raw.arg3
  offset := raw.arg4

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let position := arguments.offset.toNat
  if 2 ^ 63 ≤ position then return Errno.EINVAL.result
  let kernel := (← get).kernel
  let table ← getFileTable
  let space ← getAddressSpace
  let some descriptor ← descriptorContext? kernel table arguments.descriptor.toNat
    | return Errno.EBADF.result
  if let .error result ←
      checkPositionalWrite "pwrite64" descriptor arguments.buffer.toNat arguments.count.toNat then
    return result
  FileOperations.pwrite descriptor space position arguments.buffer arguments.count

end LinuxUser.Syscalls.Files.Pwrite64
