namespace LinuxUser

inductive SchedulingPolicy where
  | other | fifo | rr | batch | idle
  deriving DecidableEq, Inhabited

def SchedulingPolicy.number : SchedulingPolicy → Nat
  | .other => 0
  | .fifo => 1
  | .rr => 2
  | .batch => 3
  | .idle => 5

def SchedulingPolicy.ofNumber : Nat → Option SchedulingPolicy
  | 0 => some .other
  | 1 => some .fifo
  | 2 => some .rr
  | 3 => some .batch
  | 5 => some .idle
  | _ => none

def SchedulingPolicy.realtime (policy : SchedulingPolicy) : Bool :=
  policy == .fifo || policy == .rr

structure SchedulingAttributes where
  policy : SchedulingPolicy := .other
  priority : Nat := 0
  nice : Int := 0
  resetOnFork : Bool := false
  deriving DecidableEq, Inhabited

def SchedulingAttributes.onFork (attrs : SchedulingAttributes) : SchedulingAttributes :=
  if !attrs.resetOnFork then attrs
  else if attrs.policy.realtime then {}
  else { attrs with nice := max attrs.nice 0, resetOnFork := false }

end LinuxUser
