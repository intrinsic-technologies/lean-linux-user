import LinuxUser.Signal.Pending
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.RtSigprocmask

def number : BitVec 64 := 14

structure Arguments where
  how : BitVec 32
  set : BitVec 64
  oldset : BitVec 64
  size : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2, raw.arg3, raw.arg4⟩

def SIG_BLOCK : BitVec 32 := 0
def SIG_UNBLOCK : BitVec 32 := 1
def SIG_SETMASK : BitVec 32 := 2

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.size.toNat != Signal.maskSize then return Errno.EINVAL.result
  let caller ← getCurrent
  let task ← getCurrentTask
  let old := task.blockedSignals
  if arguments.set != 0 then
    let some bytes ← readUserBytes arguments.set Signal.maskSize | return Errno.EFAULT.result
    let requested := BitVec.ofNat 64 (littleEndian bytes) &&& ~~~Signal.unblockableMask
    if arguments.how > SIG_SETMASK then return Errno.EINVAL.result
    let mask := if arguments.how == SIG_BLOCK then old ||| requested
      else if arguments.how == SIG_UNBLOCK then old &&& ~~~requested else requested
    modifyKernel (·.setSignalMask caller mask)
  if arguments.oldset != 0 then
    if !(← writeUserBytes arguments.oldset (littleEndianBytes old.toNat Signal.maskSize)) then return Errno.EFAULT.result
  return 0

end LinuxUser.Syscalls.RtSigprocmask
