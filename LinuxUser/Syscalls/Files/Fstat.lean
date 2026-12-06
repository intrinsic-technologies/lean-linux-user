import LinuxUser.Syscalls.Files.StatResult
import LinuxUser.Syscalls.Files.FileInode

namespace LinuxUser.Syscalls.Files.Fstat

def number : BitVec 64 := 5

structure Arguments where
  descriptor : BitVec 32
  buffer : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  buffer := raw.arg2

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  FileInode.reportDescriptor kernel table arguments.descriptor.toNat arguments.buffer.toNat

end LinuxUser.Syscalls.Files.Fstat
