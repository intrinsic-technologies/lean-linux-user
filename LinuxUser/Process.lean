import Std.Data.TreeMap
import LinuxUser.Ids
import LinuxUser.Credentials
import LinuxUser.Signal

namespace LinuxUser

structure ResourceLimit where
  soft : BitVec 64
  hard : BitVec 64

abbrev ResourceLimits := Std.TreeMap Nat ResourceLimit compare

def ResourceLimits.limit (limits : ResourceLimits) (resource : Nat) : Recorded ResourceLimit :=
  .ofOption (limits.get? resource)

def RLIM_NLIMITS : Nat := 16

def RLIM_INFINITY : BitVec 64 := BitVec.allOnes 64

def cpuLimitGap : String := "a finite RLIMIT_CPU soft limit, which the model does not enforce"

def ResourceLimits.unlimited : ResourceLimits :=
  (List.range RLIM_NLIMITS).foldl (·.insert · ⟨RLIM_INFINITY, RLIM_INFINITY⟩) {}

def ResourceLimits.isComplete (limits : ResourceLimits) : Bool :=
  (List.range RLIM_NLIMITS).all limits.contains

def RLIMIT_CPU : Nat := 0
def RLIMIT_FSIZE : Nat := 1
def RLIMIT_DATA : Nat := 2
def RLIMIT_STACK : Nat := 3
def RLIMIT_NPROC : Nat := 6
def RLIMIT_NOFILE : Nat := 7
def RLIMIT_MEMLOCK : Nat := 8
def RLIMIT_AS : Nat := 9
def RLIMIT_SIGPENDING : Nat := 11

inductive ExitStatus where
  | exited (code : Nat)
  | killed (sig : Nat) (core : Bool := false)
  deriving DecidableEq, Inhabited

structure ResourceUsage where
  userNanoseconds : BitVec 64 := 0
  systemNanoseconds : BitVec 64 := 0
  maxRssPages : BitVec 64 := 0
  minorFaults : BitVec 64 := 0
  majorFaults : BitVec 64 := 0
  inBlocks : BitVec 64 := 0
  outBlocks : BitVec 64 := 0
  voluntarySwitches : BitVec 64 := 0
  involuntarySwitches : BitVec 64 := 0
  deriving DecidableEq, Inhabited

def ResourceUsage.add (a b : ResourceUsage) : ResourceUsage :=
  ⟨a.userNanoseconds + b.userNanoseconds, a.systemNanoseconds + b.systemNanoseconds, max a.maxRssPages b.maxRssPages,
    a.minorFaults + b.minorFaults, a.majorFaults + b.majorFaults,
    a.inBlocks + b.inBlocks, a.outBlocks + b.outBlocks,
    a.voluntarySwitches + b.voluntarySwitches, a.involuntarySwitches + b.involuntarySwitches⟩

structure ExitedLeader where
  credentials : Credentials
  blockedSignals : BitVec 64

inductive ExternalParent where
  | pid (value : BitVec 32)
  | unknown
  deriving DecidableEq

structure Process where
  limits : ResourceLimits := {}
  signalActions : Std.TreeMap Nat Signal.Action compare := {}
  parentThread : Option Tid := none
  externalParent : Option ExternalParent := none
  childSubreaper : Recorded Bool := .known false
  leaderExitStatus : Option ExitStatus := none
  coreDumped : Option Bool := none
  sharedPending : List Signal.Info := []
  signalTarget : Option Tid := none
  groupExit : Option ExitStatus := none
  exitedLeader : Option ExitedLeader := none
  observedThreadCpuNanoseconds : Nat := 0
  cpuFloor : Nat := 0
  reapedUsage : ResourceUsage := {}
  unkillableCleared : Bool := false
  deriving Inhabited

def Process.exitStatus (p : Process) : Option ExitStatus :=
  p.leaderExitStatus.map fun status => p.groupExit.getD status

def Process.action (process : Process) (signal : Nat) : Signal.Action :=
  process.signalActions.getD signal {}

def Process.afterExec (limits : ResourceLimits := {})
    (ignoredSignals : BitVec 64 := 0) : Process where
  limits := limits
  signalActions := (List.range' 1 Signal.NSIG).foldl (fun actions signal =>
    if !Signal.unblockable signal && Signal.member ignoredSignals signal
    then actions.insert signal { handler := Signal.SIG_IGN } else actions) {}

end LinuxUser
