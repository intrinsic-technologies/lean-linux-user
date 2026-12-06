import LinuxUser.FileSystem.Resolve
import LinuxUser.Syscalls.Files.PathCopyChoice
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Files.Getcwd

def number : BitVec 64 := 79

structure Arguments where
  buffer : BitVec 64
  size : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2⟩

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if (← CopyPathAllocation.read) matches .outOfMemory then return Errno.ENOMEM.result
  let files := (← get).kernel.fileSystem
  let directory := (← getFsContext).currentDirectory
  let some metadata := files.metadata.get? directory
    | throw (.gap "getcwd current-directory metadata is unknown")
  if metadata.linkCount == 0 then throw (.gap "getcwd in a removed current directory")
  let some path := files.directoryPath? directory
    | throw (.gap "getcwd current directory has no single known path from the root")
  let bytes := path ++ [0]
  if bytes.length > pathMax then return Errno.ENAMETOOLONG.result
  if bytes.length > arguments.size.toNat then return Errno.ERANGE.result
  if ← writeUserBytes arguments.buffer bytes (checkFullRange := true) then
    return BitVec.ofNat 64 bytes.length
  else return Errno.EFAULT.result

end LinuxUser.Syscalls.Files.Getcwd
