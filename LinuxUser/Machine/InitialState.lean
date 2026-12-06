import LinuxUser.Machine.Platform
import X86.Machine.Step
import X86.UserProcess.Profile

namespace LinuxUser.Machine

open X86 X86.Runtime X86.Machine X86.Helpers

def kernelCs : Nat := 0x10
def user32Cs : Nat := 0x23

def userCodeSegment : X86.Helpers.Segment :=
  { X86.UserProcess.flatCodeSegment (X86.UserProcess.gdtSelector 6 3) 3 with
    is_64bit_mode_data_segment := false }

def userStackSegment : X86.Helpers.Segment :=
  { X86.UserProcess.flatStackSegment (X86.UserProcess.gdtSelector 5 3) 3 with
    is_64bit_mode_data_segment := false }

def taskSegment : X86.Helpers.Segment := {
  selector := 0x40
  descriptor := X86.Runtime.InitializedBits.ofValue
    (((((0 : Segment_Descriptor).setLimit (BitVec.ofNat 20 Platform.tssLimit)).setBase
      (BitVec.ofNat 32 Platform.tssBase)).setType 0b1011).setP 1)
  descriptor_high := X86.Runtime.InitializedBits.ofValue
    ((0 : Descriptor_High).setBase_High (BitVec.ofNat 32 (Platform.tssBase / 2 ^ 32)))
  descriptor_valid := true
  is_stack := false
  is_code := false
  is_64bit_mode_data_segment := false }

def syscallEntry : BitVec 64 := 0xffffffff81000000

def initialProcessor (p : Machine.Platform) : X86.State Unit :=
  let b := X86.UserProcess.Profile.initialState .user (fun _ => false) () (Vector.replicate 16 0) 0
    default 0 0
  { b with
    CPL := 3
    CS := { b.CS with is_64bit_mode_data_segment := false }
    SS := { b.SS with is_64bit_mode_data_segment := false }
    DS := { b.DS with is_64bit_mode_data_segment := false }
    ES := { b.ES with is_64bit_mode_data_segment := false }
    FS := { b.FS with is_64bit_mode_data_segment := true }
    GS := { b.GS with is_64bit_mode_data_segment := true }
    CR0 := 0x80050033
    CR4 := 0x620 ||| (if p.fsgsBase then 0x10000 else 0)
    IA32_EFER := { LME := 1, LMA := 1, NXE := 1, SCE := 1 }
    IA32_STAR := BitVec.ofNat 64 ((user32Cs * 2 ^ 16 + kernelCs) * 2 ^ 32)
    IA32_LSTAR := syscallEntry
    IA32_FMASK := 0x257fd5
    GDTR := { base := 0xfffffe0000001000, limit := 16 * 8 - 1 }
    IDTR := { base := 0xfffffe0000000000, limit := 0xfff }
    TR := taskSegment
    Current_Event := .No_Event }

def initialState (p : Platform) (kernel : KernelData) : LinuxUser.KernelState :=
  { initialProcessor p with external := kernel }

def debugPending {σ : Type} (st : X86.State σ) : Bool :=
  st.Debug_Single_Step_Trap_Detected || st.Debug_Breakpoint_Trap_Detected ||
    st.Debug_Bus_Lock_Trap_Detected || st.Debug_Task_Switch_Trap_Detected

def in64BitMode {σ : Type} (st : X86.State σ) : Bool :=
  match ((In_64Bit_Mode (σ := σ)).run st).1 with
  | .ok b => b
  | .error _ => false

end LinuxUser.Machine
