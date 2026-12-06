import LinuxUser.Syscalls.Files.StatResult
import LinuxUser.Syscalls.Files.PathInit

namespace LinuxUser.Syscalls.Files.Newfstatat

def number : BitVec 64 := 262

open At

private def validFlags : BitVec 32 :=
  AT_SYMLINK_NOFOLLOW ||| AT_NO_AUTOMOUNT ||| AT_EMPTY_PATH ||| AT_STATX_SYNC_TYPE

structure Arguments where
  dirfd : BitVec 32
  path : BitVec 64
  buffer : BitVec 64
  flags : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  dirfd := raw.arg1.setWidth 32
  path := raw.arg2
  buffer := raw.arg3
  flags := raw.arg4.setWidth 32

private def emptyName (space : AddressSpace) (kernel : KernelData) (address : Nat) : Bool :=
  address = 0 || space.readByte? kernel.backing .read address = some 0

private def firstByteFaults (space : AddressSpace) (kernel : KernelData) (address : Nat) : Bool :=
  !AddressSpace.isUserAddress address || (space.readByte? kernel.backing .read address).isNone

private def report (kernel : KernelData) (found : StatResult.FoundFile) (buffer : Nat) :
    SysM (BitVec 64) := do
  let choice ← StatResult.Choice.read kernel found buffer
  StatResult.effect kernel choice

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let space ← getAddressSpace
  let fsContext ← getFsContext
  let credentials := (← getCurrentTask).credentials
  let buffer := arguments.buffer.toNat
  if arguments.flags &&& AT_EMPTY_PATH != 0 && arguments.path != 0 then
    checkUserAccess .read arguments.path.toNat 1
  let empty := arguments.flags &&& AT_EMPTY_PATH != 0 &&
    emptyName space kernel arguments.path.toNat
  if empty && 0 ≤ arguments.dirfd.toInt then
    return ← FileInode.reportDescriptor kernel table arguments.dirfd.toNat buffer
  if arguments.flags &&& ~~~validFlags != 0 then return Errno.EINVAL.result
  if empty then
    if arguments.dirfd.toInt = AT_FDCWD then
      let some metadata := kernel.fileSystem.metadata.get? fsContext.currentDirectory
        | throw (.gap "newfstatat current-directory metadata is unknown")
      return ← report kernel ⟨fsContext.currentDirectory, metadata⟩ buffer
    else return Errno.EBADF.result
  if arguments.flags &&& AT_EMPTY_PATH != 0 &&
      firstByteFaults space kernel arguments.path.toNat then
    return Errno.EFAULT.result
  let allocation ← CopyPathAllocation.read
  if let .available := allocation then checkUserString arguments.path.toNat pathMax
  match copyPath space kernel.backing arguments.path.toNat allocation with
  | .error error => return error.toErrno.result
  | .copied path =>
    match PathInit.lookupStart kernel table fsContext arguments.dirfd.toInt path with
    | .gap reason => throw (.gap reason)
    | .failed error => return error.result
    | .directory start =>
      let policy := if arguments.flags &&& AT_SYMLINK_NOFOLLOW != 0 then
        FinalComponentPolicy.withoutFollowing else .follow
      match ← (StatResult.lookupFrom kernel credentials start path policy).reply with
      | .error error => return error.result
      | .ok found => report kernel found buffer

end LinuxUser.Syscalls.Files.Newfstatat
