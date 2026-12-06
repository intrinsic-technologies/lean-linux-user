import LinuxUser.Syscalls.Files.Newfstatat
import LinuxUser.Syscalls.Files.SetAttributes
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Files.Utimensat

def number : BitVec 64 := 280

def UTIME_NOW : Nat := 2 ^ 30 - 1

def UTIME_OMIT : Nat := 2 ^ 30 - 2

structure Arguments where
  dirfd : BitVec 32
  path : BitVec 64
  times : BitVec 64
  flags : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  dirfd := raw.arg1.setWidth 32
  path := raw.arg2
  times := raw.arg3
  flags := raw.arg4.setWidth 32

def nanosecondsValid (time : TimeSpec) : Bool :=
  time.nanoseconds == UTIME_NOW || time.nanoseconds == UTIME_OMIT || time.valid

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let times ← if arguments.times == 0 then pure none else
    let some access ← readUserTimeSpec arguments.times | return Errno.EFAULT.result
    let some modification ← readUserTimeSpec (arguments.times + 16)
      | return Errno.EFAULT.result
    pure (some (access, modification))
  if times.any fun (access, modification) =>
      access.nanoseconds == UTIME_OMIT && modification.nanoseconds == UTIME_OMIT then
    return 0
  if arguments.path != 0 || arguments.dirfd.toInt == At.AT_FDCWD then
    throw (.gap "utimensat with a pathname")
  if arguments.flags != 0 then return Errno.EINVAL.result
  let some (file, metadata) ← SetAttributes.descriptorFile "utimensat" arguments.dirfd
    | return Errno.EBADF.result
  if times.any fun (access, modification) =>
      !nanosecondsValid access || !nanosecondsValid modification then
    return Errno.EINVAL.result
  let touch := times.all fun (access, modification) =>
    access.nanoseconds == UTIME_NOW && modification.nanoseconds == UTIME_NOW
  SetAttributes.notifyChange "utimensat" file metadata (.times touch)

end LinuxUser.Syscalls.Files.Utimensat
