import LinuxUser.Syscalls.Files.SetAttributes

namespace LinuxUser.Syscalls.Files.Fchown

def number : BitVec 64 := 93

def unchanged : BitVec 32 := -1

structure Arguments where
  descriptor : BitVec 32
  owner : BitVec 32
  group : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  owner := raw.arg2.setWidth 32
  group := raw.arg3.setWidth 32

def requested (id : BitVec 32) : Option UInt32 :=
  if id == unchanged then none else some ⟨id⟩

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let some (file, metadata) ← SetAttributes.descriptorFile "fchown" arguments.descriptor
    | return Errno.EBADF.result
  SetAttributes.notifyChange "fchown" file metadata
    (.owner (requested arguments.owner) (requested arguments.group))

end LinuxUser.Syscalls.Files.Fchown
