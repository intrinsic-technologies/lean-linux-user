import LinuxUser.Syscalls.Monad
import LinuxUser.Syscalls.Memory.Range
import X86.Helpers.Get_Segment_Base
import X86.Helpers.Null_Segment
import X86.Helpers.Set_Segment_Base

namespace LinuxUser.Syscalls.ArchPrctl

def number : BitVec 64 := 158

def ARCH_SET_GS : BitVec 32 := 0x1001
def ARCH_SET_FS : BitVec 32 := 0x1002
def ARCH_GET_FS : BitVec 32 := 0x1003
def ARCH_GET_GS : BitVec 32 := 0x1004
def ARCH_GET_CPUID : BitVec 32 := 0x1011
def ARCH_SET_CPUID : BitVec 32 := 0x1012
def ARCH_GET_XCOMP_SUPP : BitVec 32 := 0x1021
def ARCH_GET_XCOMP_PERM : BitVec 32 := 0x1022
def ARCH_REQ_XCOMP_PERM : BitVec 32 := 0x1023
def ARCH_GET_XCOMP_GUEST_PERM : BitVec 32 := 0x1024
def ARCH_REQ_XCOMP_GUEST_PERM : BitVec 32 := 0x1025
def ARCH_SHSTK_ENABLE : BitVec 32 := 0x5001
def ARCH_SHSTK_DISABLE : BitVec 32 := 0x5002
def ARCH_SHSTK_LOCK : BitVec 32 := 0x5003
def ARCH_SHSTK_UNLOCK : BitVec 32 := 0x5004
def ARCH_SHSTK_STATUS : BitVec 32 := 0x5005
def ARCH_MAP_VDSO_X32 : BitVec 32 := 0x2001
def ARCH_MAP_VDSO_32 : BitVec 32 := 0x2002
def ARCH_MAP_VDSO_64 : BitVec 32 := 0x2003
def ARCH_GET_UNTAG_MASK : BitVec 32 := 0x4001
def ARCH_ENABLE_TAGGED_ADDR : BitVec 32 := 0x4002
def ARCH_GET_MAX_TAG_BITS : BitVec 32 := 0x4003
def ARCH_FORCE_TAGGED_SVA : BitVec 32 := 0x4004

def xstateOptions : List (BitVec 32) := [ARCH_GET_XCOMP_SUPP, ARCH_GET_XCOMP_PERM,
  ARCH_REQ_XCOMP_PERM, ARCH_GET_XCOMP_GUEST_PERM, ARCH_REQ_XCOMP_GUEST_PERM]

def shstkOptions : List (BitVec 32) :=
  [ARCH_SHSTK_ENABLE, ARCH_SHSTK_DISABLE, ARCH_SHSTK_LOCK, ARCH_SHSTK_UNLOCK, ARCH_SHSTK_STATUS]

def ARCH_SHSTK_SHSTK : BitVec 64 := 1
def ARCH_SHSTK_WRSS : BitVec 64 := 2

def storeOptions : List (BitVec 32) := [ARCH_GET_FS, ARCH_GET_GS, ARCH_GET_XCOMP_SUPP,
  ARCH_GET_XCOMP_PERM, ARCH_GET_XCOMP_GUEST_PERM, ARCH_SHSTK_STATUS]

def XFEATURE_MASK_FPSSE : BitVec 64 := 3

def XFEATURE_MAX : Nat := 20

def unsupportedOptions : List (BitVec 32) := [ARCH_MAP_VDSO_32, ARCH_MAP_VDSO_64]

def compiledOutOptions : List (BitVec 32) := [ARCH_MAP_VDSO_X32, ARCH_GET_UNTAG_MASK,
  ARCH_ENABLE_TAGGED_ADDR, ARCH_GET_MAX_TAG_BITS, ARCH_FORCE_TAGGED_SVA]

def loadNullWithBase (segment : X86.Helpers.Segment) (base : BitVec 64) : Except Stop X86.Helpers.Segment :=
  match X86.Helpers.Null_Segment segment >>= X86.Helpers.Set_Segment_Base base with
  | .ok segment => .ok segment
  | .error _ => .error .unsupported

inductive StoreChoice where
  | stored
  | faulted
  deriving DecidableEq

def StoreChoice.toAnswers : StoreChoice → List Answer
  | .stored => []
  | .faulted => [.error Errno.EFAULT]

def StoreChoice.read : SysM StoreChoice := do
  if ← noAnswerLeft then return .stored
  let .error error ← readAnswer | throw (.input .invalid)
  if error != Errno.EFAULT then throw (.input .invalid)
  return .faulted

def store (address value : BitVec 64) : SysM (BitVec 64) := do
  checkUserAccess .write address.toNat 8
  if let .faulted ← StoreChoice.read then
    failStore address 8
    return Errno.EFAULT.result
  return if ← putUser address value then 0 else Errno.EFAULT.result

def getBase (segment : X86.Helpers.Segment) : SysM (BitVec 64) :=
  match X86.Helpers.Get_Segment_Base segment with
  | .ok base => return base
  | .error _ => throw .unsupported

def shstkPrctl (option : BitVec 32) (features : BitVec 64) : SysM (BitVec 64) := do
  if option == ARCH_SHSTK_STATUS then return ← store features 0
  let task ← getCurrentTask
  if option == ARCH_SHSTK_LOCK then
    let locked := task.shstkFeaturesLocked ||| features
    modifyCurrentTask fun current => { current with shstkFeaturesLocked := locked }
    return 0
  if features &&& task.shstkFeaturesLocked != 0 then return Errno.EPERM.result
  if features &&& (features - 1) != 0 then return Errno.EINVAL.result
  if features &&& (ARCH_SHSTK_SHSTK ||| ARCH_SHSTK_WRSS) != 0 then return Errno.EOPNOTSUPP.result
  return Errno.EINVAL.result

def execute (option : BitVec 32) (arg2 : BitVec 64) : SysM (BitVec 64) := do
  if option == ARCH_GET_CPUID then return 1
  if option == ARCH_SET_CPUID then return Errno.ENODEV.result
  if option == ARCH_GET_XCOMP_SUPP then return ← store arg2 XFEATURE_MASK_FPSSE
  if option == ARCH_GET_XCOMP_PERM || option == ARCH_GET_XCOMP_GUEST_PERM then
    return ← store arg2 0
  if option == ARCH_REQ_XCOMP_PERM || option == ARCH_REQ_XCOMP_GUEST_PERM then
    return if XFEATURE_MAX ≤ arg2.toNat then Errno.EINVAL.result else Errno.EOPNOTSUPP.result
  if option == ARCH_SET_FS || option == ARCH_SET_GS then
    if Memory.Range.taskSize ≤ arg2.toNat then return Errno.EPERM.result
    modifyEntryContext fun context =>
      if option == ARCH_SET_FS then return { context with FS := ← loadNullWithBase context.FS arg2 }
      else return { context with GS := ← loadNullWithBase context.GS arg2 }
    return 0
  if option == ARCH_GET_FS || option == ARCH_GET_GS then
    let context ← getEntryContext
    return ← store arg2 (← getBase (if option == ARCH_GET_FS then context.FS else context.GS))
  if shstkOptions.contains option then
    return ← shstkPrctl option arg2
  if compiledOutOptions.contains option then return Errno.EINVAL.result
  if unsupportedOptions.contains option then throw .unsupported
  return Errno.EINVAL.result

end LinuxUser.Syscalls.ArchPrctl
