import LinuxUser.Syscalls.Files.StatResult
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Files.Readlink

def number : BitVec 64 := 89

structure Arguments where
  path : BitVec 64
  buffer : BitVec 64
  size : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1, raw.arg2, raw.arg3.setWidth 32⟩

private def linkText (found : StatResult.FoundFile) (emptyPath : Bool) :
    SysM (Except Errno (List UInt8)) := do
  match found.metadata.fileSystemType with
  | none => throw (.gap "readlink filesystem type is unknown")
  | some type =>
    unless type.properties.modelsGetattr do
      throw (.gap "readlink filesystem is neither ext4, tmpfs nor devtmpfs")
  match found.metadata.kind with
  | .regular | .directory | .device _ =>
    return .error (if emptyPath then Errno.ENOENT else Errno.EINVAL)
  | .symbolicLink target =>
    if found.metadata.encrypted != some false then
      throw (.gap "readlink of a symbolic link that may be encrypted")
    if target.isEmpty || target.contains 0 then
      throw (.gap "readlink of an invalid symbolic-link target")
    return .ok target

def readFound (found : StatResult.FoundFile) (emptyPath : Bool) (buffer : BitVec 64) (size : Nat) :
    SysM (BitVec 64) := do
  match ← linkText found emptyPath with
  | .error error => return error.result
  | .ok target =>
    let text := target.take size
    return if ← writeUserBytes buffer text (checkFullRange := true) then
      BitVec.ofNat 64 text.length else Errno.EFAULT.result

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.size.toInt ≤ 0 then return Errno.EINVAL.result
  let kernel := (← get).kernel
  let space ← getAddressSpace
  let fsContext ← getFsContext
  let credentials := (← getCurrentTask).credentials
  let allocation ← CopyPathAllocation.read
  if let .available := allocation then checkUserString arguments.path.toNat pathMax
  match copyPath space kernel.backing arguments.path.toNat allocation with
  | .error .emptyPath =>
    let some metadata := kernel.fileSystem.metadata.get? fsContext.currentDirectory
      | throw (.gap "readlink current-directory metadata is unknown")
    readFound ⟨fsContext.currentDirectory, metadata⟩ (emptyPath := true) arguments.buffer
      arguments.size.toNat
  | .error error => return error.toErrno.result
  | .copied path =>
    match ← (StatResult.lookup kernel fsContext credentials path .withoutFollowing).reply with
    | .error error => return error.result
    | .ok found => readFound found (emptyPath := false) arguments.buffer arguments.size.toNat

end LinuxUser.Syscalls.Files.Readlink
