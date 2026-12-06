import LinuxUser.Syscalls.Files.SetAttributes

namespace LinuxUser.Syscalls.Files.Fchmod

def number : BitVec 64 := 91

structure Arguments where
  descriptor : BitVec 32
  mode : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  mode := raw.arg2.setWidth 32

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let some (file, metadata) ← SetAttributes.descriptorFile "fchmod" arguments.descriptor
    | return Errno.EBADF.result
  SetAttributes.notifyChange "fchmod" file metadata (.mode arguments.mode)

end LinuxUser.Syscalls.Files.Fchmod
