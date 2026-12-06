import LinuxUser.Poll

namespace LinuxUser.Eventfd

structure State where
  counter : BitVec 64
  semaphore : Bool
  deriving DecidableEq, BEq

def maximum : Nat := 2 ^ 64 - 2

def State.readiness (state : State) : BitVec 16 :=
  (if state.counter != 0 then Poll.POLLIN else 0) |||
  (if state.counter.toNat < maximum then Poll.POLLOUT else 0) |||
  (if state.counter.toNat = 2 ^ 64 - 1 then Poll.POLLERR else 0)

def State.readValue (state : State) : BitVec 64 :=
  if state.semaphore && state.counter != 0 then 1 else state.counter

def State.canWrite (state : State) (value : BitVec 64) : Bool :=
  state.counter.toNat + value.toNat ≤ maximum

end LinuxUser.Eventfd
