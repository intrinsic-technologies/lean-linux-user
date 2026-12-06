import X86.State
import X86.Syntax.Operands

namespace LinuxUser.Machine

open X86 X86.Helpers X86.Runtime

structure ThreadContext where
  GPR : Runtime.Array 32 (Bits 64)
  RIP : Bits 64
  RFLAGS : RFLAGS_Type
  ZMM : Runtime.Array 32 (Bits 512)
  K : Runtime.Array 8 (Bits 64)
  MXCSR : MXCSR_Type
  FP87 : Runtime.Array 8 (F80_Type)
  FP87_Control : FP87_Control_Type
  FP87_Status : FP87_Status_Type
  FP87_Tag_Word : Bits 16
  FP87_FIP : Bits 64
  FP87_FDP : Bits 64
  FP87_FOP : Bits 11
  FP87_FCS : Bits 16
  FP87_FDS : Bits 16
  PKRU : Bits 32
  SSP : SSP_Type
  XINIT_BV : Bits 64
  CS : Segment
  SS : Segment
  DS : Segment
  ES : Segment
  FS : Segment
  GS : Segment
  Branch_Taken : Bool
  Debug_Single_Step_Trap_Detected : Bool
  Debug_Task_Switch_Trap_Detected : Bool
  Debug_Breakpoint_Trap_Detected : Bool
  Debug_Bus_Lock_Trap_Detected : Bool
  Debug_Breakpoints_Matched : Bits 4
  Repeat_String_Operation : Bool
  Repeat_String_RF_Pending : Bool
  Repeat_String_RF_Pending_RIP : Bits 64
  Event_Blocked : Event_Blocked_Record
  «Monitor::Address» : Bits 64
  «Monitor::Is_Armed» : Bool
  «Monitor::Is_User_Monitor» : Bool
  «TSX::HLE_Active» : Bool
  «TSX::HLE_Nest_Count» : Int
  «TSX::HLE_Restart_RIP» : Bits 64
  «TSX::RTM_Active» : Bool
  «TSX::RTM_Fallback_RIP» : Bits 64
  «TSX::RTM_Nest_Count» : Int
  «TSX::SUSLDTRK_Active» : Bool
  CET_Tracker_Updated : Bool
  deriving DecidableEq

namespace ThreadContext

def capture {σ : Type} (st : X86.State σ) : ThreadContext where
  GPR := st.GPR
  RIP := st.RIP
  RFLAGS := st.RFLAGS
  ZMM := st.ZMM
  K := st.K
  MXCSR := st.MXCSR
  FP87 := st.FP87
  FP87_Control := st.FP87_Control
  FP87_Status := st.FP87_Status
  FP87_Tag_Word := st.FP87_Tag_Word
  FP87_FIP := st.FP87_FIP
  FP87_FDP := st.FP87_FDP
  FP87_FOP := st.FP87_FOP
  FP87_FCS := st.FP87_FCS
  FP87_FDS := st.FP87_FDS
  PKRU := st.PKRU
  SSP := st.SSP
  XINIT_BV := st.XINIT_BV
  CS := st.CS
  SS := st.SS
  DS := st.DS
  ES := st.ES
  FS := st.FS
  GS := st.GS
  Branch_Taken := st.Branch_Taken
  Debug_Single_Step_Trap_Detected := st.Debug_Single_Step_Trap_Detected
  Debug_Task_Switch_Trap_Detected := st.Debug_Task_Switch_Trap_Detected
  Debug_Breakpoint_Trap_Detected := st.Debug_Breakpoint_Trap_Detected
  Debug_Bus_Lock_Trap_Detected := st.Debug_Bus_Lock_Trap_Detected
  Debug_Breakpoints_Matched := st.Debug_Breakpoints_Matched
  Repeat_String_Operation := st.Repeat_String_Operation
  Repeat_String_RF_Pending := st.Repeat_String_RF_Pending
  Repeat_String_RF_Pending_RIP := st.Repeat_String_RF_Pending_RIP
  Event_Blocked := st.Event_Blocked
  «Monitor::Address» := st.«Monitor::Address»
  «Monitor::Is_Armed» := st.«Monitor::Is_Armed»
  «Monitor::Is_User_Monitor» := st.«Monitor::Is_User_Monitor»
  «TSX::HLE_Active» := st.«TSX::HLE_Active»
  «TSX::HLE_Nest_Count» := st.«TSX::HLE_Nest_Count»
  «TSX::HLE_Restart_RIP» := st.«TSX::HLE_Restart_RIP»
  «TSX::RTM_Active» := st.«TSX::RTM_Active»
  «TSX::RTM_Fallback_RIP» := st.«TSX::RTM_Fallback_RIP»
  «TSX::RTM_Nest_Count» := st.«TSX::RTM_Nest_Count»
  «TSX::SUSLDTRK_Active» := st.«TSX::SUSLDTRK_Active»
  CET_Tracker_Updated := st.CET_Tracker_Updated

def install {σ : Type} (c : ThreadContext) (st : X86.State σ) : X86.State σ :=
  { st with
    GPR := c.GPR, RIP := c.RIP, RFLAGS := c.RFLAGS, ZMM := c.ZMM, K := c.K, MXCSR := c.MXCSR
    FP87 := c.FP87, FP87_Control := c.FP87_Control, FP87_Status := c.FP87_Status
    FP87_Tag_Word := c.FP87_Tag_Word, FP87_FIP := c.FP87_FIP, FP87_FDP := c.FP87_FDP
    FP87_FOP := c.FP87_FOP, FP87_FCS := c.FP87_FCS, FP87_FDS := c.FP87_FDS, PKRU := c.PKRU
    SSP := c.SSP, XINIT_BV := c.XINIT_BV, CS := c.CS, SS := c.SS, DS := c.DS, ES := c.ES
    FS := c.FS, GS := c.GS, Branch_Taken := c.Branch_Taken
    Debug_Single_Step_Trap_Detected := c.Debug_Single_Step_Trap_Detected
    Debug_Task_Switch_Trap_Detected := c.Debug_Task_Switch_Trap_Detected
    Debug_Breakpoint_Trap_Detected := c.Debug_Breakpoint_Trap_Detected
    Debug_Bus_Lock_Trap_Detected := c.Debug_Bus_Lock_Trap_Detected
    Debug_Breakpoints_Matched := c.Debug_Breakpoints_Matched
    Repeat_String_Operation := c.Repeat_String_Operation
    Repeat_String_RF_Pending := c.Repeat_String_RF_Pending
    Repeat_String_RF_Pending_RIP := c.Repeat_String_RF_Pending_RIP
    Event_Blocked := c.Event_Blocked, «Monitor::Address» := c.«Monitor::Address»
    «Monitor::Is_Armed» := c.«Monitor::Is_Armed»
    «Monitor::Is_User_Monitor» := c.«Monitor::Is_User_Monitor»
    «TSX::HLE_Active» := c.«TSX::HLE_Active»
    «TSX::HLE_Nest_Count» := c.«TSX::HLE_Nest_Count»
    «TSX::HLE_Restart_RIP» := c.«TSX::HLE_Restart_RIP»
    «TSX::RTM_Active» := c.«TSX::RTM_Active»
    «TSX::RTM_Fallback_RIP» := c.«TSX::RTM_Fallback_RIP»
    «TSX::RTM_Nest_Count» := c.«TSX::RTM_Nest_Count»
    «TSX::SUSLDTRK_Active» := c.«TSX::SUSLDTRK_Active»
    CET_Tracker_Updated := c.CET_Tracker_Updated }

def installUser {σ : Type} (c : ThreadContext) (st : X86.State σ) : X86.State σ :=
  { c.install st with CPL := 3, Next_IP := c.RIP }

open X86.Syntax (Reg)

def get (c : ThreadContext) (reg : Reg) : BitVec 64 :=
  c.GPR[reg.fin.val]'(by have := reg.fin.isLt; omega)

def set (c : ThreadContext) (reg : Reg) (v : BitVec 64) : ThreadContext :=
  { c with GPR := Vector.set c.GPR reg.fin.val v (by have := reg.fin.isLt; omega) }

def inShadow (c : ThreadContext) : Bool :=
  c.Event_Blocked.MOVSS_BLOCKING || c.Event_Blocked.STI_BLOCKING

end ThreadContext

end LinuxUser.Machine
