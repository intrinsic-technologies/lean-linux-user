import LinuxUser.Memory.AddressSpace
import LinuxUser.Time

namespace LinuxUser

inductive FutexKey where
  | address (space : AddressSpaceId) (address : Nat) (isPrivate : Bool)
  | backing (page : BackingStore.PageId) (offset : Nat)
  | file (page : AddressSpace.FilePage) (offset : Nat)
  deriving DecidableEq

def FutexKey.isPrivate : FutexKey → Bool
  | .address _ _ isPrivate => isPrivate
  | .backing _ _ | .file _ _ => false

structure FutexWait where
  key : FutexKey
  address : BitVec 64
  expected : BitVec 32
  bitset : BitVec 32
  deadline : Option Deadline := none
  deriving DecidableEq

end LinuxUser
