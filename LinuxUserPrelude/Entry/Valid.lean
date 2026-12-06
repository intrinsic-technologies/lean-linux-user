import LinuxUserPrelude.Entry.Load
import Prelude.Bytes.Chunked

namespace LinuxUserPrelude

open LinuxUser

def StackRoom (s : KernelState) (bytes : Nat) : Prop :=
  let rsp := ((Machine.ThreadContext.capture s).get .rsp).toNat
  bytes ≤ rsp ∧ rsp ≤ AddressSpace.userAddressLimit ∧
    ∃ space, s.external.currentSpace? = some space ∧
      ∀ offset, offset < bytes → ∃ mapping,
        space.mappingAt? (rsp - bytes + offset) = some mapping ∧
          mapping.growsDown = true ∧ mapping.permissions.allows .write = true ∧
          mapping.backing.any s.external.backing.allocated = true

def taskProcess? (state : KernelState) (tid : Tid) : Option Process := do
  let task ← state.external.task? tid
  state.external.process? task.process

def softLimit? (state : KernelState) (tid : Tid) (resource : Nat) : Option (BitVec 64) := do
  let process ← taskProcess? state tid
  let limit ← (process.limits.limit resource).toOption
  return limit.soft

structure ValidEntry (initial : KernelState) (tid : Tid) (file : Prelude.Bytes.Chunked)
    (launch : Loader.Launch) (stackBytes : Nat) : Prop where
  loaded : ∃ input, LoadedWith Machine.Profile.platform file input launch initial tid
  tidPositive : 0 < tid.val
  tidBounded : tid.val < pidMaxLimit
  stack : StackRoom initial stackBytes

end LinuxUserPrelude
