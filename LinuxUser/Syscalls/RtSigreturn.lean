import LinuxUser.Signal.Frame
import LinuxUser.Syscalls.Sigaltstack
import LinuxUser.Syscalls.Return

namespace LinuxUser.Syscalls.RtSigreturn

open Signal.Frame

def number : BitVec 64 := 15

def execute : SysM Outcome := do
  let context ← getEntryContext
  let kernel := (← get).kernel
  let task ← getCurrentTask
  let sp := context.get .rsp
  if sp.toNat < 8 then throw (.gap "rt_sigreturn stack underflow")
  let frame := sp.toNat - 8
  if !AddressSpace.isUserRange frame frameSize then
    throw (.gap "rt_sigreturn frame outside user addresses")
  checkUserAccess .read frame infoOffset
  let data ← liftM ((read kernel frame infoOffset).mapError Stop.gap)
  let word := fun offset => BitVec.ofNat 64 (littleEndianAt data offset 8)
  let flags := word ucontextOffset
  if flags &&& UC_FP_XSTATE != 0 then throw (.gap "rt_sigreturn XSAVE context")
  let cs := BitVec.ofNat 16 (littleEndianAt data csOffset 2) ||| 3
  let ss := BitVec.ofNat 16 (littleEndianAt data ssOffset 2) ||| 3
  let ssAccepted := ss == Machine.userStackSegment.selector ||
    (flags &&& UC_STRICT_RESTORE_SS == 0 && ss == 3)
  if cs != Machine.userCodeSegment.selector || !ssAccepted then
    throw (.gap "rt_sigreturn nonstandard segments")
  let requested := Sigaltstack.decode ((data.drop stackOffset).take 24)
  let stack := (Sigaltstack.update task.signalStack requested sp).toOption.getD task.signalStack
  let restored := registers.zipIdx.foldl (fun context (reg, index) =>
    context.set reg (word (contextOffset + index*8))) context
  let entryFlags := context.get .r11
  let restored := { restored with
    RIP := word ripOffset
    CS := Machine.userCodeSegment, SS := Machine.userStackSegment
    RFLAGS := (entryFlags &&& ~~~restoredFlags) ||| (word rflagsOffset &&& restoredFlags)
    Repeat_String_Operation := false, Repeat_String_RF_Pending := false
    Debug_Single_Step_Trap_Detected := false }
  let caller ← getCurrent
  modifyKernel (·.setSignalMask caller (word maskOffset &&& ~~~Signal.unblockableMask))
  modifyCurrentTask fun task => { task with
    signalStack := stack
    restartBlock := none }
  return .restores restored (word fpOffset)

end LinuxUser.Syscalls.RtSigreturn
