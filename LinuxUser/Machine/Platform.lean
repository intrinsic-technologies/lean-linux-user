import LinuxUser.Step
import X86.Machine.Bindings
import X86.Machine.Ram
import X86.Helpers.Calculate_Page_Fault_Error_Code
import X86.Helpers.Report_Page_Fault
import X86.Helpers.Flags_To_Save_On_Exception
import X86.Helpers.Should_Push_Error_Code

namespace LinuxUser

namespace Machine

structure Platform where
  bindings : X86.Machine.Bindings
  fsgsBase : Bool := true

namespace Platform

open X86.Runtime X86.Helpers

def cpuVendor (p : Platform) : Option (BitVec 32 × BitVec 32 × BitVec 32) :=
  match p.bindings.processor.cpuid 0 false 0 0 with
  | .ok (_, ebx, ecx, edx) => some (ebx, ecx, edx)
  | .error _ => none

def readByte (kernel : KernelData) (address : Nat) : UInt8 :=
  match kernel.currentSpace? with
  | none => 0
  | some space => space.readByte kernel.backing address

def writeByte (kernel : KernelData) (address : Nat) (byte : UInt8) : KernelData :=
  match kernel.currentSpace? with
  | none => kernel
  | some space => { kernel with backing := space.writeByte kernel.backing address byte }

def tssBase : Nat := 0xfffffe0000003000

def tssLimit : Nat := 0x4087

def tssByte? (address : Nat) : Option UInt8 :=
  if address = tssBase + 102 then some (UInt8.ofNat (tssLimit + 1))
  else if address = tssBase + 103 then some (UInt8.ofNat ((tssLimit + 1) / 256))
  else none

instance : X86.Machine.PhysicalMemory KernelData where
  read kernel address :=
    if address.toNat < 2 ^ 47 then readByte kernel address.toNat
    else (tssByte? address.toNat).getD (readByte kernel address.toNat)
  write kernel address byte := writeByte kernel address.toNat byte

def access : Memory_Access_Type → AddressSpace.Access
  | .Memory_Read => .read
  | .Memory_Write | .Memory_Read_Modify_Write => .write
  | .Memory_Execute => .execute

def supported {σ : Type} (state : X86.State σ) : Bool :=
  state.CPL == 3 && state.CR0.PE == 1 && state.CR0.PG == 1 && state.CR4.PAE == 1 &&
  state.IA32_EFER.LMA == 1 && state.IA32_EFER.NXE == 1 && state.CR4.LA57 == 0 &&
  state.CR4.PKE == 0 && state.CR4.PKS == 0 && state.CR4.CET == 0 &&
  state.VMX_Operation_Mode == .Outside_VMX_Operation && !state.«SMM::In_SMM»

def pageFault {α : Type} (linear : Address_Translation) (mode : Memory_Access_Type)
    (notPresent : Bool) : SpecM X86.Exception KernelState α := do
  let code ← Calculate_Page_Fault_Error_Code linear mode notPresent
  liftM (Report_Page_Fault code linear.linear_address)

def fragment (linear : Address_Translation) (mode : Memory_Access_Type)
    (pageFaultPresent : Bool := true) :
    SpecM X86.Exception KernelState Translation := do
  let state ← get
  let address := linear.linear_address.toNat
  if address + linear.num_bytes.toNat > 2 ^ 47 then
    throw (.externalFailure "linux-user: address outside the lower canonical range")
  let some space := state.external.currentSpace?
    | throw (.externalFailure "linux-user: missing current address space")
  let some mapping := space.mappingAt? address
    | return ← pageFault linear mode true
  let pagePermissions := mapping.pagePermissions
  if !pagePermissions.allows (access mode) then
    let present := mapping.present && pagePermissions.allows .read &&
      (access mode != .write || pageFaultPresent)
    return ← pageFault linear mode !present
  return {
    size_in_bytes := linear.num_bytes
    linear_address := linear.linear_address
    guest_physical_address := linear.linear_address
    physical_address := linear.linear_address
    is_write_allowed := pagePermissions.write
    is_user_mode_address := true
    is_execute_disabled := !pagePermissions.execute
    is_shadow_stack_address := false
    is_guest_physical_address_valid := false
    page_pat_pcd_pwt := 0
    memory_type := .Memory_Type_Write_Back }

def tssTranslation (linear : Address_Translation) : Translation := {
  size_in_bytes := linear.num_bytes
  linear_address := linear.linear_address
  guest_physical_address := linear.linear_address
  physical_address := linear.linear_address
  is_write_allowed := false
  is_user_mode_address := false
  is_execute_disabled := true
  is_shadow_stack_address := false
  is_guest_physical_address_valid := false
  page_pat_pcd_pwt := 0
  memory_type := .Memory_Type_Write_Back }

def translate (linear : Address_Translation) (mode : Memory_Access_Type)
    (pageFaultPresent : Bool := true) :
    SpecM X86.Exception KernelState Address_Translation := do
  if !(supported (← get)) then throw (.externalFailure "linux-user: unsupported processor mode")
  if linear.is_implicit_supervisor_mode_access && mode == .Memory_Read &&
      (List.range linear.num_bytes.toNat).all
        (fun offset => (tssByte? (linear.linear_address.toNat + offset)).isSome) then
    return { linear with is_split_access := false, translation1 := tssTranslation linear }
  if linear.translation_cpl != 3 || linear.is_implicit_supervisor_mode_access || linear.is_shadow_stack_access then
    throw (.externalFailure "linux-user: unsupported access mode")
  let address := linear.linear_address.toNat
  let available := BackingStore.pageSize - address % BackingStore.pageSize
  if linear.num_bytes ≤ 0 || linear.num_bytes.toNat > available + BackingStore.pageSize then
    throw (.externalFailure "linux-user: unsupported access length")
  if linear.num_bytes.toNat ≤ available then
    let first ← fragment linear mode pageFaultPresent
    return { linear with is_split_access := false, translation1 := first }
  else
    let first ← fragment { linear with num_bytes := Int.ofNat available } mode pageFaultPresent
    let second ← fragment {
      linear with linear_address := BitVec.ofNat 64 (address + available)
                  num_bytes := linear.num_bytes - Int.ofNat available } mode pageFaultPresent
    return { linear with is_split_access := true, translation1 := first, translation2 := second }

def deliver (event : Vectored_Event_Type) (vector : Int) (error : BitVec 32)
    (returnIp : BitVec 64) : SpecM X86.Exception KernelState Unit := do
  X86.Runtime.assert (0 ≤ vector && vector < 256)
  let cpu ← get
  if cpu.CPL != 3 then throw (.externalFailure "linux-user: exception outside user mode")
  if event != .Hardware_Exception && event != .Software_Exception_INT3_Or_INTO then
    throw (.externalFailure "linux-user: unsupported interrupt")
  let kernel := cpu.external
  let some tid := kernel.current
    | throw (.externalFailure "linux-user: exception without a current task")
  let some task := kernel.task? tid
    | throw (.externalFailure "linux-user: exception for a missing task")
  let .user := task.phase
    | throw (.externalFailure "linux-user: exception outside an active user task")
  let flags ← Flags_To_Save_On_Exception event vector
  let hasCode ← Should_Push_Error_Code event vector
  let trap : Trap := {
    vector := vector.toNat, errorCode := if hasCode then some (error.setWidth 64) else none
    cr2 := if vector == PF_Exception then cpu.CR2 else task.signalFault.cr2 }
  modify fun state => { state with
    RIP := returnIp, RFLAGS := flags, Branch_Taken := true
    external := state.external.setTask tid { task with phase := .trapped trap } }

end Platform

end Machine

end LinuxUser
