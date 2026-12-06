import LinuxUser.Memory.UserCopy
import LinuxUser.Memory.StackGrowth
import LinuxUser.Rseq
import LinuxUser.Signal
import LinuxUser.Signal.Pending
import LinuxUser.Machine.InitialState
import X86.Instructions.FXSAVE
import X86.Instructions.FXRSTOR

namespace LinuxUser.Signal.Frame

open X86.Syntax

def restorerOffset : Nat := 0
def ucontextOffset : Nat := 8
def stackOffset : Nat := 24
def contextOffset : Nat := 48
def ripOffset : Nat := 176
def rflagsOffset : Nat := 184
def csOffset : Nat := 192
def ssOffset : Nat := 198
def errorOffset : Nat := 200
def fpOffset : Nat := 232
def maskOffset : Nat := 304
def infoOffset : Nat := 312
def frameSize : Nat := 440

def fpSize : Nat := 512
def redZone : Nat := 128

def UC_FP_XSTATE : BitVec 64 := 1
def UC_SIGCONTEXT_SS : BitVec 64 := 2
def UC_STRICT_RESTORE_SS : BitVec 64 := 4

def clearedFlags : BitVec 64 := 0x10500
def restoredFlags : BitVec 64 := 0x50dd5

def registers : List Reg :=
  [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15,
   .rdi, .rsi, .rbp, .rbx, .rdx, .rax, .rcx, .rsp]

structure Field where
  offset : Nat
  size : Nat
  value : Nat

def writeFields (kernel : KernelData) (base : Nat) (fields : List Field) :
    Except String KernelData :=
  fields.foldlM (fun kernel field => do
    let some next := kernel.copyToUser (base + field.offset) (littleEndianBytes field.value field.size)
      | throw "signal frame user-memory write fault"
    pure next) kernel

structure Growths where
  failing : List Nat := []
  made : Nat := 0
  deriving Inhabited

def growFor (kernel : KernelData) (task : Task) (address length : Nat) (growths : Growths) :
    KernelData × Growths :=
  match StackGrowth.accessOutcome kernel task.space ((kernel.limits? task).getD {}) .write address
      length with
  | .grows start count permissions kind =>
    let next := { growths with made := growths.made + 1 }
    if growths.failing.contains growths.made then (kernel, next)
    else (StackGrowth.grow kernel task.space start count permissions kind, next)
  | .notStack | .refuses => (kernel, growths)

inductive Unwritten where
  | failed (kernel : KernelData) (growths : Growths)
  | gap (reason : String)

def writeFault (kernel : KernelData) (task : Task) (address length : Nat) (left : KernelData)
    (growths : Growths) : Unwritten :=
  if (kernel.pastEndStop? task.space .write address length).isSome then
    .gap KernelData.pastEndGapReason
  else .failed left growths

def writeGrowing (kernel : KernelData) (task : Task) (base : Nat) (fields : List Field)
    (growths : Growths) : Except Unwritten (KernelData × Growths) :=
  fields.foldlM (fun (kernel, growths) field => do
    let address := base + field.offset
    let (kernel, growths) := growFor kernel task address field.size growths
    let some next := kernel.copyToUser address (littleEndianBytes field.value field.size)
      | throw (writeFault kernel task address field.size kernel growths)
    pure (next, growths)) (kernel, growths)

def read (kernel : KernelData) (base size : Nat) : Except String (List UInt8) := do
  let some space := kernel.currentSpace? | throw "signal frame without address space"
  let some result := space.readBytes kernel.backing base size
    | throw "signal frame user-memory read fault"
  return result

def clearFp (context : Machine.ThreadContext) : Machine.ThreadContext :=
  { context with
    FP87 := Vector.replicate 8 0, FP87_Control := 0x37f
    FP87_Status := 0, FP87_Tag_Word := 0xffff
    FP87_FIP := 0, FP87_FDP := 0
    FP87_FOP := 0, FP87_FCS := 0, FP87_FDS := 0
    MXCSR := 0x1f80, ZMM := Vector.replicate 32 0 }

def checkContext (context : Machine.ThreadContext) : Except String Unit := do
  if context.CS.selector != Machine.userCodeSegment.selector ||
      context.SS.selector != Machine.userStackSegment.selector then
    throw "signal delivery with nonstandard segments"
  if context.PKRU != 0 || context.SSP != 0 || context.K != Vector.replicate 8 0 ||
      (List.range 32).any (fun i =>
        if i < 16 then context.ZMM[i]!.toNat / 2^128 != 0 else context.ZMM[i]! != 0) then
    throw "signal extended processor state outside x86-64-v1"

inductive FpUnsaved where
  | fault
  | unsupported
  deriving DecidableEq

def saveFpArea (platform : Machine.Platform) (state : KernelState) (address : BitVec 64) :
    Except FpUnsaved KernelState :=
  letI : X86.Machine.Bindings := platform.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate⟩
  let (result, state) := (X86.Instructions.Operations.FXSAVE true state.DS address 64).run state
  match result with
  | .ok _ => .ok state
  | .error (.raised _) => .error .fault
  | .error _ => .error .unsupported

def saveFp (platform : Machine.Platform) (state : KernelState) (address : BitVec 64) :
    Except String KernelState :=
  (saveFpArea platform state address).mapError fun _ =>
    "signal floating-point state save fault or unsupported FXSAVE profile"

def clearedPrefix (kernel : KernelData) (task : Task) (address length : Nat) : KernelData :=
  match kernel.space? task.space with
  | none => kernel
  | some space =>
    let reached := space.accessiblePrefix kernel.backing .write address length
    (kernel.copyToUser address (List.replicate reached 0)).getD kernel

def fpAlignment : Nat := 64
def frameAlignment : Nat := 16
def returnSlot : Nat := 8

structure Placement where
  fp : Nat
  frame : Nat
  overflows : Bool

def place (action : Action) (stack : AltStack) (rsp : BitVec 64) : Placement :=
  let below := rsp - BitVec.ofNat 64 redZone
  let entering := action.flags &&& SA_ONSTACK != 0 && stack.status below == 0
  let top := if entering then stack.address + stack.size else below
  let fp := (top - BitVec.ofNat 64 fpSize).toNat / fpAlignment * fpAlignment
  let aligned := (BitVec.ofNat 64 fp - BitVec.ofNat 64 frameSize).toNat / frameAlignment *
    frameAlignment
  let frame := BitVec.ofNat 64 aligned - BitVec.ofNat 64 returnSlot
  { fp, frame := frame.toNat
    overflows := (entering || stack.onStack rsp) && !stack.contains frame }

def contextFields (action : Action) (task : Task) (context : Machine.ThreadContext)
    (fp : Nat) : List Field :=
  let stack := task.signalStack
  let fault := task.signalFault
  [⟨ucontextOffset, 8, (UC_SIGCONTEXT_SS ||| UC_STRICT_RESTORE_SS).toNat⟩, ⟨16, 8, 0⟩,
   ⟨stackOffset, 8, stack.address.toNat⟩, ⟨stackOffset + 8, 4, stack.flags.toNat⟩,
   ⟨stackOffset + 16, 8, stack.size.toNat⟩, ⟨restorerOffset, 8, action.restorer.toNat⟩] ++
  (registers.zipIdx.map fun (reg, i) => ⟨contextOffset + i*8, 8, (context.get reg).toNat⟩) ++
  [⟨ripOffset, 8, context.RIP.toNat⟩, ⟨rflagsOffset, 8, context.RFLAGS.toNat⟩,
   ⟨csOffset, 2, context.CS.selector.toNat⟩, ⟨csOffset + 2, 4, 0⟩,
   ⟨ssOffset, 2, context.SS.selector.toNat⟩, ⟨errorOffset, 8, fault.errorCode.toNat⟩,
   ⟨errorOffset + 8, 8, fault.trapNumber.toNat⟩, ⟨errorOffset + 16, 8, task.blockedSignals.toNat⟩,
   ⟨errorOffset + 24, 8, fault.cr2.toNat⟩, ⟨fpOffset, 8, fp⟩,
   ⟨maskOffset, 8, task.blockedSignals.toNat⟩]

def infoFields (info : Info) : List Field :=
  [⟨0, 4, info.number⟩, ⟨4, 4, info.errno.toNat⟩, ⟨8, 4, info.code.toNat⟩,
   ⟨12, 4, 0⟩, ⟨16, 8, info.address.toNat⟩] ++
    (if info.number == SIGCHLD && info.code.toInt > 0 then
      [⟨24, 4, info.childStatus.toNat⟩, ⟨28, 4, 0⟩, ⟨32, 8, info.userTicks.toNat⟩,
       ⟨40, 8, info.systemTicks.toNat⟩, ⟨48, 80, 0⟩]
     else [⟨24, 4, info.syscall.toNat⟩, ⟨28, 4, info.arch.toNat⟩, ⟨32, 96, 0⟩])

def fpTrailerFields : List Field :=
  [⟨464, 4, 0x46505853⟩, ⟨468, 4, fpSize + 4⟩, ⟨472, 8, 0⟩, ⟨480, 4, fpSize⟩, ⟨484, 28, 0⟩]

def handlerContext (context : Machine.ThreadContext) (action : Action) (info : Info)
    (frame : Nat) : Machine.ThreadContext :=
  let context := (clearFp context).set .rax 0 |>.set .rdi (BitVec.ofNat 64 info.number)
    |>.set .rsi (BitVec.ofNat 64 (frame + infoOffset))
    |>.set .rdx (BitVec.ofNat 64 (frame + ucontextOffset)) |>.set .rsp (BitVec.ofNat 64 frame)
  { context with
    RIP := action.handler
    RFLAGS := BitVec.and context.RFLAGS (~~~clearedFlags)
    Repeat_String_Operation := false, Repeat_String_RF_Pending := false
    Debug_Single_Step_Trap_Detected := false }

private def deliverFrame (platform : Machine.Platform) (state : KernelState) (action : Action)
    (info : Info) (growths : Growths) : Except Unwritten (KernelState × Growths) := do
  let context := Machine.ThreadContext.capture state
  let kernel := state.external
  (checkContext context).mapError Unwritten.gap
  let some task := kernel.currentTask? | throw (.gap "signal delivery without task")
  if action.flags &&& SA_RESTORER == 0 then throw (.failed kernel growths)
  let ⟨fp, frame, overflows⟩ := place action task.signalStack (context.get .rsp)
  if overflows || !AddressSpace.isUserRange fp fpSize then throw (.failed kernel growths)
  let (kernel, growths) := growFor kernel task fp fpSize growths
  let kernel := kernel.copyFilePages task.space fp fpSize
  let saved ← match saveFpArea platform { state with external := kernel } (BitVec.ofNat 64 fp) with
    | .ok saved => pure saved
    | .error .fault =>
      throw (writeFault kernel task fp fpSize (clearedPrefix kernel task fp fpSize) growths)
    | .error .unsupported =>
      throw (.gap "signal floating-point state save with FXSAVE bindings the platform lacks")
  let (kernel, growths) ← writeGrowing saved.external task fp fpTrailerFields growths
  if !AddressSpace.isUserRange frame frameSize then throw (.failed kernel growths)
  let (kernel, growths) ← writeGrowing kernel task frame (contextFields action task context fp)
    growths
  let (kernel, growths) ← if action.flags &&& SA_SIGINFO != 0 then
    writeGrowing kernel task (frame + infoOffset) (infoFields info) growths
    else pure (kernel, growths)
  let context := handlerContext context action info frame
  return ({ context.install saved with external := kernel, Next_IP := context.RIP }, growths)

def deliver (platform : Machine.Platform) (state : KernelState) (action : Action) (info : Info)
    (growths : Growths := {}) : Except Unwritten (KernelState × Growths) :=
  match deliverFrame platform state action info growths with
  | .error (.gap reason) => .error (.gap reason)
  | .error (.failed kernel growths) =>
    if Rseq.areasKept state.external kernel then .error (.failed kernel growths)
    else .error (.gap Rseq.areaChangeGapReason)
  | .ok (entered, growths) =>
    if Rseq.areasKept state.external entered.external then .ok (entered, growths)
    else .error (.gap Rseq.areaChangeGapReason)

def resetOneShot (kernel : KernelData) (tid : Tid) (signal : Nat) (action : Action) : KernelData :=
  if action.flags &&& SA_RESETHAND == 0 then kernel else
  match kernel.task? tid with
  | none => kernel
  | some task => kernel.modifyProcess task.process fun process => { process with
      signalActions := process.signalActions.insert signal { action with handler := SIG_DFL } }

def delivered (kernel : KernelData) (tid : Tid) (signal : Nat) (action : Action) : KernelData :=
  let own := if action.flags &&& SA_NODEFER == 0 then bit signal else 0
  let kernel := match kernel.task? tid with
    | some task => kernel.setSignalMask tid ((task.blockedSignals ||| action.mask ||| own) &&& ~~~unblockableMask)
    | none => kernel
  let kernel := kernel.modifyTask tid fun task => { task with
    signalStack := if task.signalStack.flags &&& SS_AUTODISARM != 0 then {} else task.signalStack }
  resetOneShot kernel tid signal action

def restoreFp (platform : Machine.Platform) (state : KernelState) (address : BitVec 64) :
    Except String KernelState := do
  if address == 0 then return (clearFp (Machine.ThreadContext.capture state)).install state
  letI : X86.Machine.Bindings := platform.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨Machine.Platform.translate⟩
  let (result, state) := (X86.Instructions.Operations.FXRSTOR true state.DS address 64).run state
  match result with
  | .ok _ => return state
  | .error _ => throw "signal floating-point state restoration fault"

end LinuxUser.Signal.Frame
