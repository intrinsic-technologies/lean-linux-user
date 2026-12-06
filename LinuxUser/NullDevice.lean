import LinuxUser.Syscalls.Files.Transfer

namespace LinuxUser.NullDevice

open Syscalls Syscalls.Files

def readResult (position request : Nat) : BitVec 64 :=
  if TransferRangeValid position request then 0 else Errno.EINVAL.result

def writeResult (position request : Nat) : BitVec 64 :=
  if TransferRangeValid position request then BitVec.ofNat 64 (min request maxRwCount)
  else Errno.EINVAL.result

end LinuxUser.NullDevice
