import LinuxUser.Signal.Frame

namespace LinuxUser.Signal

open X86.Helpers in
def fpUnmasked (trap : Trap) (fsw : FP87_Status_Type) (fcw : FP87_Control_Type)
    (mxcsr : X86.MXCSR_Type) : FP_Exception_Flags_Type :=
  if trap.is MF_Exception then fsw.Exception_Flags &&& ~~~fcw.Exception_Masks
  else mxcsr.Exception_Flags &&& ~~~mxcsr.Exception_Masks

open X86.Helpers in
def trapSignal (trap : Trap) (state : KernelState) : Option Nat :=
  if trap.is DE_Exception then some SIGFPE
  else if trap.is DB_Exception || trap.is Trap.BP_Exception then some SIGTRAP
  else if trap.is UD_Exception then some SIGILL
  else if trap.is NP_Exception || trap.is SS_Exception || trap.is AC_Exception then some SIGBUS
  else if trap.is GP_Exception || trap.is PF_Exception then some SIGSEGV
  else if trap.is MF_Exception || trap.is XM_Exception then
    if fpUnmasked trap state.FP87_Status state.FP87_Control state.MXCSR != 0 then some SIGFPE
    else none
  else none

def pastEndFault (s : KernelData) (task : Task) (trap : Trap) : Bool :=
  trap.is X86.Helpers.PF_Exception &&
    match s.mappingAt? task.space trap.cr2.toNat with
    | some mapping => mapping.pastEnd && mapping.permissions.allows
        (if trap.faultAccess == .write then .write else .read)
    | none => false

def pastEndGap (s : KernelData) (task : Task) (trap : Trap) : Bool :=
  pastEndFault s task trap && (s.mappingAt? task.space trap.cr2.toNat).any s.pastEndMayBeMapped

def fpExceptionCode (unmasked : X86.Helpers.FP_Exception_Flags_Type) : Option Nat :=
  if unmasked.IE == 1 then some FPE_FLTINV
  else if unmasked.ZE == 1 then some FPE_FLTDIV
  else if unmasked.OE == 1 then some FPE_FLTOVF
  else if unmasked.UE == 1 || unmasked.DE == 1 then some FPE_FLTUND
  else if unmasked.PE == 1 then some FPE_FLTRES
  else none

open X86.Helpers in
def trapInfo (s : KernelState) (task : Task) (trap : Trap) (signal : Nat) :
    Option (Info × FaultRecord) := do
  let pageFault := trap.is PF_Exception
  let (code, address) ←
    if trap.is DE_Exception then some (FPE_INTDIV, s.RIP)
    else if trap.is Trap.BP_Exception || trap.is NP_Exception || trap.is SS_Exception ||
        trap.is GP_Exception then some (SI_KERNEL, 0)
    else if trap.is UD_Exception then some (ILL_ILLOPN, s.RIP)
    else if trap.is AC_Exception then some (BUS_ADRALN, 0)
    else if pageFault then
      let code := if signal == SIGBUS then BUS_ADRERR
        else if (s.external.mappingAt? task.space trap.cr2.toNat).isSome then SEGV_ACCERR
        else SEGV_MAPERR
      some (code, trap.cr2)
    else if trap.is MF_Exception || trap.is XM_Exception then
      (fpExceptionCode (fpUnmasked trap s.FP87_Status s.FP87_Control s.MXCSR)).map (·, s.RIP)
    else none
  let errorCode := trap.errorCode.getD 0
  return ({ number := signal, code := BitVec.ofNat 32 code, address },
          { trapNumber := BitVec.ofNat 64 trap.vector
            errorCode := if pageFault && trap.cr2.toNat ≥ AddressSpace.userAddressLimit
              then errorCode ||| ((0 : Page_Fault_Error_Code).setP 1).setWidth 64 else errorCode
            cr2 := if pageFault then trap.cr2 else task.signalFault.cr2 })

end LinuxUser.Signal
