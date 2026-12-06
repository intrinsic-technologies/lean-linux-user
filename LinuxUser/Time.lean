import Std.Data.TreeMap
import LinuxUser.Ids

namespace LinuxUser

def nanosecondsPerSecond : Nat := 1000000000
def nanosecondsPerMicrosecond : Nat := 1000

def userHz : Nat := 100

structure TimeSpec where
  seconds : BitVec 64
  nanoseconds : Nat
  deriving DecidableEq, Inhabited

def TimeSpec.valid (time : TimeSpec) : Bool := time.nanoseconds < nanosecondsPerSecond

def TimeSpec.toNanoseconds (time : TimeSpec) : Int :=
  time.seconds.toInt * nanosecondsPerSecond + time.nanoseconds

def TimeSpec.cpuNanoseconds (time : TimeSpec) : Nat :=
  (BitVec.ofInt 64 time.toNanoseconds).toNat

def KTIME_MAX : Int := 2 ^ 63 - 1

def KTIME_SEC_MAX : Int := KTIME_MAX / nanosecondsPerSecond

def TimeSpec.toKtime (time : TimeSpec) : Int :=
  if time.seconds.toInt ≥ KTIME_SEC_MAX then KTIME_MAX
  else time.toNanoseconds

def TimeSpec.after (time : TimeSpec) (nanoseconds : Nat) : TimeSpec :=
  let total := time.toNanoseconds + nanoseconds
  if total < 2 ^ 63 * nanosecondsPerSecond then
    ⟨BitVec.ofInt 64 (total / nanosecondsPerSecond), (total % nanosecondsPerSecond).toNat⟩
  else time

def TimeSpec.encode (time : TimeSpec) : List UInt8 :=
  (List.range 16).map fun index => UInt8.ofNat
    (if index < 8 then time.seconds.toNat / 2 ^ (8 * index)
     else time.nanoseconds / 2 ^ (8 * (index - 8)))

structure Timezone where
  minutesWest : BitVec 32 := 0
  dstTime : BitVec 32 := 0
  deriving DecidableEq, Inhabited

def Timezone.encode (timezone : Timezone) : List UInt8 :=
  (List.range 8).map fun index => UInt8.ofNat
    (if index < 4 then timezone.minutesWest.toNat / 2 ^ (8 * index)
     else timezone.dstTime.toNat / 2 ^ (8 * (index - 4)))

inductive Clock where
  | realtime
  | monotonic
  | processCpu (process : ProcessId)
  | threadCpu (tid : Tid)
  | monotonicRaw
  | realtimeCoarse
  | monotonicCoarse
  | boottime
  | realtimeAlarm
  | boottimeAlarm
  | tai
  deriving DecidableEq, Ord

def Clock.nondecreasing : Clock → Bool
  | .realtime | .realtimeCoarse | .realtimeAlarm | .tai => false
  | _ => true

structure Deadline where
  clock : Clock
  nanoseconds : Int
  deriving DecidableEq

def Deadline.latest : Int := KTIME_MAX

structure Sleep where
  deadline : Deadline
  slack : Nat
  remainder : Option (BitVec 64)
  deriving DecidableEq

def Sleep.latest (sleep : Sleep) : Int :=
  min (sleep.deadline.nanoseconds + sleep.slack) Deadline.latest

def Clock.followsSleep : Clock → Bool
  | .monotonic | .boottime | .boottimeAlarm => true
  | _ => false

structure TimeState where
  observations : Std.TreeMap Clock TimeSpec compare := {}
  timezone : Timezone := {}
  deriving Inhabited

def Clock.sinceBoot : Clock → Bool
  | .monotonic | .monotonicRaw | .monotonicCoarse | .boottime | .boottimeAlarm => true
  | _ => false

def Clock.nonnegative : Clock → Bool
  | .monotonic | .boottime | .boottimeAlarm => true
  | _ => false

def Clock.mayRead (clock : Clock) (time : TimeSpec) : Bool :=
  time.valid && (!clock.nonnegative || 0 ≤ time.toNanoseconds) &&
    (!clock.sinceBoot || -KTIME_SEC_MAX ≤ time.seconds.toInt) && match clock with
    | .threadCpu _ | .processCpu _ =>
      (BitVec.ofInt 64 time.toNanoseconds).toInt == time.toNanoseconds
    | _ => true

def TimeState.observe (state : TimeState) (clock : Clock) (time : TimeSpec) :
    Option TimeState := do
  guard (clock.mayRead time)
  if !clock.nondecreasing then return state
  let previous := state.observations.get? clock
  match clock with
  | .threadCpu _ | .processCpu _ =>
    guard (previous.all (·.cpuNanoseconds ≤ time.cpuNanoseconds))
  | _ => guard (previous.all (·.toNanoseconds ≤ time.toNanoseconds))
  return { state with observations := state.observations.insert clock time }

def TimeState.elapse (state : TimeState) (nanoseconds : Nat) : TimeState :=
  { state with observations := state.observations.map fun clock time =>
      if clock.followsSleep then time.after nanoseconds else time }

end LinuxUser
