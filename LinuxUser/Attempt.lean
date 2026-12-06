import LinuxUser.Machine.InitialState
import LinuxUser.Machine.Forms
import LinuxUser.Memory.UserCopy
import LinuxUser.Memory.StackGrowth

namespace LinuxUser.Attempt

open X86 X86.Runtime X86.Machine X86.Helpers LinuxUser.Machine

def fetch (kernel : KernelData) (address : Nat) : Option UInt8 := do
  let space ← kernel.currentSpace?
  let mapping ← space.mappingAt? address
  guard mapping.pagePermissions.execute
  return space.readByte kernel.backing address

inductive Result where
  | reject
  | completed (state : KernelState)
  | syscall (state : KernelState)
  | trap (trap : Trap) (state : KernelState)
  | gap (reason : Gap)
  deriving Inhabited

def classify (tid : Tid) (state : KernelState) : Result :=
  if state.external.current != some tid then
    .gap (.step "the instruction changed the current task")
  else match state.external.task? tid with
  | none => .gap (.step "the instruction removed the current task")
  | some task => match task.phase with
    | .trapped trap => .trap trap state
    | .parked _ | .syscall _ | .starting _ _ | .blocked _ _ | .interrupted _ _ | .exiting _ | .exec => .gap (.step "the instruction changed the current execution phase")
    | .user =>
      if state.CPL = 3 then
        if !in64BitMode state then .gap (.feature "compatibility mode")
        else if debugPending state then .gap (.feature "a pending debug trap")
        else .completed state
      else if state.CPL = 0 && state.RIP = syscallEntry && !debugPending state then
        .syscall state
      else .gap (.step "arrival outside user mode and the system-call entry")

def repairWrite? (kernel : KernelData) (tid : Tid) (trap : Trap) : Option KernelData := do
  guard (trap.is X86.Helpers.PF_Exception && trap.faultAccess == .write)
  let task ← kernel.task? tid
  let mapping ← kernel.mappingAt? task.space trap.cr2.toNat
  guard mapping.permissions.write
  let kernel ← kernel.copyFilePage task.space (trap.cr2.toNat / BackingStore.pageSize)
  return kernel.modifyTask tid fun task => { task with phase := .user }

def growStack? (kernel : KernelData) (tid : Tid) (trap : Trap) (fails : Bool) :
    Option KernelData := do
  guard (trap.is X86.Helpers.PF_Exception && !fails)
  let task ← kernel.task? tid
  let .grows start count permissions kind :=
      StackGrowth.outcome kernel task.space ((kernel.limits? task).getD {}) trap.cr2.toNat
    | none
  return (StackGrowth.grow kernel task.space start count permissions kind).modifyTask tid
    fun task => { task with phase := .user }

def maxStackGrowths : Nat := 16

abbrev translation (pageFaultPresent : Bool) : Translate_Linear_To_Physical.Semantics KernelData :=
  ⟨Platform.translate (pageFaultPresent := pageFaultPresent)⟩

abbrev delivery : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩

abbrev Accelerators :=
  ∀ [Bindings], KernelState → ∀ (pageFaultPresent : Bool),
    X86.Machine.Accelerators (σ := KernelData) (translation pageFaultPresent) delivery

def runRestarting (p : Machine.Platform) (tid : Tid) (tsc : BitVec 64)
    (pageFaultPresent : Bool) (failingStackGrowth : Option Nat) (accelerators : Accelerators) :
    Nat → List Bool → KernelState → Result
  | 0, _, _ => .gap (.step "more restarts than mapped pages and stack growths")
  | fuel + 1, bits, state =>
    if let some reason := refusal (fetch state.external) state.RIP then .gap (.feature reason) else
    letI : Bindings := { p.bindings with timestamp := fun {_} => ⟨pure tsc⟩ }
    match X86.Machine.step
      { state with oracle := .ofList bits }
      (translation pageFaultPresent) delivery (accelerators state pageFaultPresent) with
    | none => .gap (.step "the generated step does not finish")
    | some (.ended _ _) => .gap (.step "the generated step ended execution")
    | some (.failed (.externalFailure reason) _) => .gap (.step reason)
    | some (.failed _ _) => .gap (.step "the generated step failed")
    | some (.next after) =>
      match classify tid after with
      | .trap trap stopped =>
        let restart (failingStackGrowth : Option Nat) (repaired : KernelData) :=
          runRestarting p tid tsc pageFaultPresent failingStackGrowth accelerators fuel
            (bits.drop stopped.oracle.position) { stopped with external := repaired }
        match repairWrite? stopped.external tid trap with
        | some repaired => restart failingStackGrowth repaired
        | none =>
          match growStack? stopped.external tid trap (failingStackGrowth == some 0) with
          | some repaired => restart (failingStackGrowth.map (· - 1)) repaired
          | none => .trap trap stopped
      | result => result

def run (p : Machine.Platform) (state : KernelState) {tid : Tid}
    (task : KernelData.UserExecution state.external tid) (inputs : StepInputs)
    (accelerators : Accelerators := fun _ _ => {}) : Result :=
  if state.CPL != 3 then .reject else
  runRestarting p tid inputs.tsc inputs.pageFaultPresent inputs.failingStackGrowth accelerators
    (task.space.pages.size + maxStackGrowths + 1) inputs.bits state

end LinuxUser.Attempt
