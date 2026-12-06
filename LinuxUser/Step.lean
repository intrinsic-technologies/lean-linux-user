import LinuxUser.KernelState
import LinuxUser.Syscalls.Answer

namespace LinuxUser

inductive Gap where
  | syscall (number : Nat)
  | step (what : String)
  | feature (what : String)
  | environment (what : String)
  deriving DecidableEq, Inhabited

def Gap.isEnvironment : Gap → Bool
  | .environment _ => true
  | _ => false

structure StepInputs where
  bits : List Bool := []
  tsc : BitVec 64 := 0
  pageFaultPresent : Bool := true
  failingStackGrowth : Option Nat := none
  failingFrameGrowths : List Nat := []
  deriving DecidableEq, Inhabited

inductive Decision where
  | schedule (t : Tid)
  | run (inputs : StepInputs)
  | reply (answers : List Syscalls.Answer)
  | resume (t : Tid) (answers : List Syscalls.Answer)
  | trigger (file : OpenFileId) (answers : List Syscalls.Answer)
  | network (socket : SocketId) (event : Socket.NetworkEvent)
  | externalPipeEnd (id : PipeId)
  | reapExternal (pid : ProcessId)
  deriving DecidableEq, Inhabited

inductive Event where
  | trap (t : Tid) (trap : Trap)
  | exit (process : ProcessId) (status : ExitStatus)
  | execLoaderDeath (process : ProcessId) (file : FileId)
  | guestStore (t : Tid) (space : AddressSpaceId) (address : Nat) (bytes : List UInt8)
  | socketOutput (socket : SocketId) (output : Socket.NetworkOutput)
  deriving DecidableEq, Inhabited

namespace Step

inductive Result where
  | reject
  | gap (reason : Gap)
  | brokenInvariant (what : String)
  | next (s : KernelState) (events : List Event)
  deriving Inhabited

def Result.ofStop (unsupportedGap : Gap) : Syscalls.Stop → Result
  | .input _ => .reject
  | .unsupported => .gap unsupportedGap
  | .gap reason => .gap (.feature reason)
  | .environment reason => .gap (.environment reason)
  | .invariant reason => .brokenInvariant reason

end Step

def Gap.unsupportedForm : Gap :=
  .feature "an unsupported form in a step outside a syscall's reply"

end LinuxUser
