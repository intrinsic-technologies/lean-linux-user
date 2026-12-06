import LinuxUser.Syscalls.Time.Operations
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Time.Gettimeofday

def number : BitVec 64 := 96

structure Arguments where
  timeval : BitVec 64
  timezone : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1, raw.arg2⟩

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.timeval != 0 then
    let time ← readTime .realtime
    if !(← writeUser64 arguments.timeval time.seconds) then return Errno.EFAULT.result
    if !(← writeUser64 (arguments.timeval + 8) (BitVec.ofNat 64 (time.nanoseconds / 1000))) then
      return Errno.EFAULT.result
  if arguments.timezone != 0 then
    let timezone := (← get).kernel.time.timezone
    if !(← writeUserBytes arguments.timezone timezone.encode) then return Errno.EFAULT.result
  return 0

end LinuxUser.Syscalls.Time.Gettimeofday
