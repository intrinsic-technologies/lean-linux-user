import LinuxUser.Process
import LinuxUser.Wait
import LinuxUser.Credentials
import LinuxUser.Ids
import LinuxUser.SchedulingAttributes
import LinuxUser.Machine.ThreadContext
import LinuxUser.Memory.AddressSpace
import LinuxUser.Seccomp.Bpf
import LinuxUser.Syscalls.Errno
import X86.Helpers.Page_Fault_Error_Code
import X86.Helpers.Exception_Vector_Numbers

namespace LinuxUser

structure Trap where
  vector : Nat
  errorCode : Option (BitVec 64)
  cr2 : BitVec 64
  deriving DecidableEq, Inhabited

def Trap.BP_Exception : Int := 3

def Trap.is (trap : Trap) (vector : Int) : Bool :=
  trap.vector == vector.toNat

def Trap.pageFaultCode (code : BitVec 64) : X86.Helpers.Page_Fault_Error_Code :=
  code.setWidth 32

def Trap.faultAccess (trap : Trap) : AddressSpace.Access :=
  match trap.errorCode.map Trap.pageFaultCode with
  | some code => if code.I_D == 1 then .execute else if code.W_R == 1 then .write else .read
  | none => .read

structure SyscallReturnPoint where
  rip : BitVec 64
  rflags : BitVec 64
  deriving DecidableEq

structure SyscallEntry where
  context : Machine.ThreadContext
  deriving DecidableEq

def SyscallEntry.returnPoint (entry : SyscallEntry) : SyscallReturnPoint :=
  ⟨entry.context.get .rcx, entry.context.get .r11⟩

namespace Task

inductive ExitStage where
  | cleanup | release | notify
  deriving DecidableEq

structure ExitWork where
  status : ExitStatus
  stage : ExitStage
  childTidStore : Option (BitVec 64)
  wait : Option Wait
  pfExiting : Bool
  deriving DecidableEq

inductive Phase where
  | user
  | parked (context : Machine.ThreadContext)
  | syscall (entry : SyscallEntry)
  | blocked (entry : SyscallEntry) (wait : Wait)
  | interrupted (entry : SyscallEntry) (code : Syscalls.Errno)
  | trapped (trap : Trap)
  | starting (context : Machine.ThreadContext) (childTidAddress : BitVec 64)
  | exiting (work : ExitWork)
  | exec
  deriving DecidableEq

def Phase.isUser : Phase → Bool
  | .user => true
  | .parked _ | .syscall _ | .trapped _ | .starting _ _ | .blocked _ _ | .interrupted _ _ | .exiting _ | .exec => false

def Phase.syscallEntry? : Phase → Option SyscallEntry
  | .user | .parked _ | .trapped _ | .starting _ _ | .blocked _ _ | .interrupted _ _ | .exiting _ | .exec => none
  | .syscall entry => some entry

end Task

structure RseqRegistration where
  address : BitVec 64
  length : BitVec 32
  signature : BitVec 32
  deriving DecidableEq

def RseqRegistration.abiSize : Nat := 32

def RseqRegistration.valid (registration : RseqRegistration) : Bool :=
  let size := RseqRegistration.abiSize
  let address := registration.address.toNat
  let length := registration.length.toNat
  registration.address != 0 &&
    length ≥ size &&
    address % size == 0 &&
    AddressSpace.isUserRange address length

structure Task where
  process : ProcessId
  threadOrder : Nat := 0
  space : AddressSpaceId := ⟨0⟩
  fileTable : FileTableId := ⟨0⟩
  fsContext : FsContextId := ⟨0⟩
  credentials : Credentials := { fsuid := 0, fsgid := 0 }
  schedAttrs : SchedulingAttributes := {}
  processCpuSample : Option Nat := none
  timerSlack : Nat := 50000
  defaultTimerSlack : Nat := timerSlack
  phase : Task.Phase
  blockedSignals : BitVec 64 := 0
  pendingSignals : List Signal.Info := []
  sharedSignalWake : Bool := false
  signalFault : Signal.FaultRecord := {}
  signalStack : Signal.AltStack := {}
  clearChildTid : BitVec 64 := 0
  shstkFeaturesLocked : BitVec 64 := 0
  name : List UInt8 := []
  noNewPrivs : Bool := false
  robustHead : BitVec 64 := 0
  rseq : Option RseqRegistration := none
  rseqNotify : Bool := false
  seccompFilters : List Seccomp.Bpf.Filter := []
  restartBlock : Option Wait := none
  deriving DecidableEq

def Task.exitWork (task : Task) : Option Task.ExitWork :=
  match task.phase with
  | .exiting work => some work
  | _ => none

def Task.pfExiting (task : Task) : Bool :=
  task.exitWork.any (·.pfExiting)

def Task.holdsResources (task : Task) : Bool :=
  !(task.exitWork.any (·.stage == .notify))

def Task.heldWait (task : Task) : Option Wait :=
  match task.phase with
  | .blocked _ wait => some wait
  | .exiting work => if task.holdsResources then work.wait else none
  | _ => none

def Task.unblockedSignals (task : Task) (pending := task.pendingSignals) : List Signal.Info :=
  pending.filter fun info => !Signal.member task.blockedSignals info.number

def Task.signalPending (task : Task) : Bool :=
  task.sharedSignalWake || !task.unblockedSignals.isEmpty

def Task.nextSignal? (task : Task) (pending := task.pendingSignals) : Option Signal.Info :=
  let deliverable := task.unblockedSignals pending
  let faults := deliverable.filter fun info => Signal.synchronous info.number
  (if faults.isEmpty then deliverable else faults).foldl (fun best info =>
    match best with
    | some lowest => if info.number < lowest.number then some info else some lowest
    | none => some info) none

end LinuxUser
