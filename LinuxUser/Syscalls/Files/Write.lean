import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.Write.Targets
import LinuxUser.Syscalls.Files.FileOperations

namespace LinuxUser.Syscalls.Files.Write

def number : BitVec 64 := 1

structure Arguments where
  descriptor : BitVec 32
  buffer : BitVec 64
  count : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  buffer := raw.arg2
  count := raw.arg3

def execute (arguments : Arguments) : SysM Outcome := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let space ← getAddressSpace
  let some descriptor ← descriptorContext? kernel table arguments.descriptor.toNat
    | return .returns Errno.EBADF.result
  let check ← checkWrite "write" descriptor arguments.buffer.toNat arguments.count.toNat
  let access ← match check with
    | .error result => return .returns result
    | .ok access => pure access
  FileOperations.write descriptor space arguments.buffer arguments.count access

end LinuxUser.Syscalls.Files.Write
