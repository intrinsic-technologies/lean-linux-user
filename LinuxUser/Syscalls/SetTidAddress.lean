import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.SetTidAddress

def number : BitVec 64 := 218

def execute (tidptr : BitVec 64) : SysM (BitVec 64) := do
  let tid ← getCurrent
  modifyCurrentTask ({ · with clearChildTid := tidptr })
  return BitVec.ofNat 64 tid.val

end LinuxUser.Syscalls.SetTidAddress
