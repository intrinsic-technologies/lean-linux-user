import LinuxUser.Syscalls.Eventfd
import LinuxUser.Syscalls.Return
import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Kvm.Mapping
import X86.UserProcess.IdentityMap

namespace LinuxUser.Kvm

open Syscalls

def KVMIO : Nat := 0xae
def _IOC_TYPESHIFT : Nat := 8
def _IOC_TYPEMASK : Nat := 0xff

def KVM_GET_API_VERSION : BitVec 64 := 0xae00
def KVM_CREATE_VM : BitVec 64 := 0xae01
def KVM_GET_MSR_INDEX_LIST : BitVec 64 := 0xc004ae02
def KVM_CHECK_EXTENSION : BitVec 64 := 0xae03
def KVM_GET_VCPU_MMAP_SIZE : BitVec 64 := 0xae04
def KVM_GET_SUPPORTED_CPUID : BitVec 64 := 0xc008ae05

def KVM_CREATE_VCPU : BitVec 64 := 0xae41
def KVM_SET_USER_MEMORY_REGION : BitVec 64 := 0x4020ae46
def KVM_SET_TSS_ADDR : BitVec 64 := 0xae47
def KVM_CREATE_IRQCHIP : BitVec 64 := 0xae60
def KVM_IRQFD : BitVec 64 := 0x4020ae76
def KVM_CREATE_PIT2 : BitVec 64 := 0x4040ae77
def KVM_IOEVENTFD : BitVec 64 := 0x4040ae79

def KVM_RUN : BitVec 64 := 0xae80
def KVM_GET_REGS : BitVec 64 := 0x8090ae81
def KVM_SET_REGS : BitVec 64 := 0x4090ae82
def KVM_GET_SREGS : BitVec 64 := 0x8138ae83
def KVM_SET_SREGS : BitVec 64 := 0x4138ae84
def KVM_SET_MSRS : BitVec 64 := 0x4008ae89
def KVM_SET_FPU : BitVec 64 := 0x41a0ae8d
def KVM_GET_LAPIC : BitVec 64 := 0x8400ae8e
def KVM_SET_LAPIC : BitVec 64 := 0x4400ae8f
def KVM_SET_CPUID2 : BitVec 64 := 0x4008ae90

def KVM_API_VERSION : Nat := 12
def KVM_CAP_IRQCHIP : Nat := 0
def KVM_CAP_USER_MEMORY : Nat := 3
def KVM_CAP_SET_TSS_ADDR : Nat := 4
def KVM_CAP_EXT_CPUID : Nat := 7
def KVM_CAP_NR_MEMSLOTS : Nat := 10
def KVM_CAP_MP_STATE : Nat := 14
def KVM_CAP_IRQFD : Nat := 32
def KVM_CAP_PIT2 : Nat := 33
def KVM_CAP_PIT_STATE2 : Nat := 35
def KVM_CAP_IOEVENTFD : Nat := 36
def KVM_CAP_ADJUST_CLOCK : Nat := 39
def KVM_CAP_VCPU_EVENTS : Nat := 41
def KVM_CAP_DEBUGREGS : Nat := 50
def KVM_CAP_XSAVE : Nat := 55
def KVM_CAP_MAX_VCPUS : Nat := 66
def KVM_CAP_MULTI_ADDRESS_SPACE : Nat := 118
def KVM_CAP_MAX_VCPU_ID : Nat := 128
def KVM_CAP_IMMEDIATE_EXIT : Nat := 136
def KVM_CAP_XSAVE2 : Nat := 208
def maxCpuidEntries : Nat := 256
def maxMsrEntries : Nat := 256
def maxMsrIndexEntries : Nat := 256
def bootVcpuId : Nat := 0

private def maxUserMemorySlots : Nat := 32764
def maxMemoryRegionPages : Nat := 2 ^ 31 - 1
def apicGuestAddress : Nat := 0xfee00000

def KVM_MEM_LOG_DIRTY_PAGES : Nat := 1
def KVM_MEM_READONLY : Nat := 2
def memorySlotAddressSpaceShift : Nat := 16

def cpuidHeaderSize : Nat := 8
def cpuidEntrySize : Nat := 40
def cpuidCountOffset : Nat := 0
def msrListHeaderSize : Nat := 4
def msrIndexSize : Nat := 4
def msrListCountOffset : Nat := 0
def userMemoryRegionSize : Nat := 32
def userMemoryRegionSlotOffset : Nat := 0
def userMemoryRegionFlagsOffset : Nat := 4
def userMemoryRegionGuestAddressOffset : Nat := 8
def userMemoryRegionLengthOffset : Nat := 16
def userMemoryRegionAddressOffset : Nat := 24
def pitConfigSize : Nat := 64
def irqfdSize : Nat := 32
def irqfdDescriptorOffset : Nat := 0
def irqfdGsiOffset : Nat := 4
def irqfdFlagsOffset : Nat := 8
def KVM_IRQFD_FLAG_DEASSIGN : Nat := 1
def KVM_IRQFD_FLAG_RESAMPLE : Nat := 2
def ioeventfdSize : Nat := 64
def ioeventfdDescriptorOffset : Nat := 20
def ioeventfdFlagsOffset : Nat := 24
def KVM_IOEVENTFD_FLAG_DEASSIGN : Nat := 4

def regsSize : Nat := 144
def sregsSize : Nat := 312
def fpuSize : Nat := 416
def lapicSize : Nat := 1024
def sregsCodeBaseOffset : Nat := 0
def sregsCodeSelectorOffset : Nat := 12
def sregsCr0Offset : Nat := 224
def sregsApicBaseOffset : Nat := 272
def MSR_IA32_APICBASE_BSP : Nat := 0x100
def X86_CR0_PE : Nat := 1
def sregsCodeLongOffset : Nat := 19
def sregsCr4Offset : Nat := 248
def sregsEferOffset : Nat := 264
def X86_CR0_NW : Nat := 1 <<< 29
def X86_CR0_CD : Nat := 1 <<< 30
def X86_CR0_PG : Nat := 1 <<< 31
def X86_CR4_VME : Nat := 1 <<< 0
def X86_CR4_PVI : Nat := 1 <<< 1
def X86_CR4_TSD : Nat := 1 <<< 2
def X86_CR4_DE : Nat := 1 <<< 3
def X86_CR4_PSE : Nat := 1 <<< 4
def X86_CR4_PAE : Nat := 1 <<< 5
def X86_CR4_MCE : Nat := 1 <<< 6
def X86_CR4_PGE : Nat := 1 <<< 7
def X86_CR4_PCE : Nat := 1 <<< 8
def X86_CR4_OSFXSR : Nat := 1 <<< 9
def X86_CR4_OSXMMEXCPT : Nat := 1 <<< 10
def X86_CR4_UMIP : Nat := 1 <<< 11
def X86_CR4_LA57 : Nat := 1 <<< 12
def X86_CR4_VMXE : Nat := 1 <<< 13
def X86_CR4_FSGSBASE : Nat := 1 <<< 16
def X86_CR4_PCIDE : Nat := 1 <<< 17
def X86_CR4_OSXSAVE : Nat := 1 <<< 18
def X86_CR4_SMEP : Nat := 1 <<< 20
def X86_CR4_SMAP : Nat := 1 <<< 21
def X86_CR4_PKE : Nat := 1 <<< 22
def X86_CR4_CET : Nat := 1 <<< 23
def X86_CR4_LAM_SUP : Nat := 1 <<< 28
def EFER_SCE : Nat := 1 <<< 0
def EFER_LME : Nat := 1 <<< 8
def EFER_LMA : Nat := 1 <<< 10
def EFER_NX : Nat := 1 <<< 11
def EFER_SVME : Nat := 1 <<< 12
def EFER_LMSLE : Nat := 1 <<< 13
def EFER_FFXSR : Nat := 1 <<< 14
def EFER_AUTOIBRS : Nat := 1 <<< 21
def X2APIC_ENABLE : Nat := 1 <<< 10
def MSR_IA32_APICBASE_ENABLE : Nat := 1 <<< 11
def apicBaseReservedBits : Nat := 0x2ff
def apicBaseRefused (value : Nat) : Bool :=
  value &&& apicBaseReservedBits != 0 ||
    (value &&& X2APIC_ENABLE != 0 && value &&& MSR_IA32_APICBASE_ENABLE == 0)
def resetCodeSelector : Nat := 0xf000
def resetCodeBase : Nat := 0xffff0000
def resetRip : Nat := 0xfff0
def msrsHeaderSize : Nat := 8
def msrEntrySize : Nat := 16
def msrsCountOffset : Nat := 0
def msrEntryIndexOffset : Nat := 0
def msrEntryDataOffset : Nat := 8
def MSR_IA32_APICBASE : Nat := 0x1b
def MSR_MTRRdefType : Nat := 0x2ff
def MSR_LSTAR : Nat := 0xc0000082
def MSR_CSTAR : Nat := 0xc0000083
def MSR_FS_BASE : Nat := 0xc0000100
def MSR_GS_BASE : Nat := 0xc0000101
def MSR_KERNEL_GS_BASE : Nat := 0xc0000102
def MTRR_DEF_TYPE_TYPE : Nat := 0xff
def MTRR_DEF_TYPE_FE : Nat := 0x400
def MTRR_DEF_TYPE_E : Nat := 0x800
def MTRR_TYPE_UNCACHABLE : Nat := 0
def MTRR_TYPE_WRCOMB : Nat := 1
def MTRR_TYPE_WRTHROUGH : Nat := 4
def MTRR_TYPE_WRPROT : Nat := 5
def MTRR_TYPE_WRBACK : Nat := 6
def validMtrrTypes : List Nat :=
  [MTRR_TYPE_UNCACHABLE, MTRR_TYPE_WRCOMB, MTRR_TYPE_WRTHROUGH, MTRR_TYPE_WRPROT, MTRR_TYPE_WRBACK]
def fiveLevelLinearAddressWidth : Nat := 57
def MSR_KVM_WALL_CLOCK : Nat := 0x11
def MSR_KVM_WALL_CLOCK_NEW : Nat := 0x4b564d00
def MSR_KVM_ASYNC_PF_ACK : Nat := 0x4b564d07
def HV_X64_MSR_HYPERCALL : Nat := 0x40000001
def HV_X64_MSR_VP_ASSIST_PAGE : Nat := 0x40000073
def guestWritingMsrs : List Nat :=
  [MSR_KVM_WALL_CLOCK, MSR_KVM_WALL_CLOCK_NEW, MSR_KVM_ASYNC_PF_ACK, HV_X64_MSR_HYPERCALL,
    HV_X64_MSR_VP_ASSIST_PAGE]

def uint8Size : Nat := 1
def uint16Size : Nat := 2
def uint32Size : Nat := 4
def uint64Size : Nat := 8

def runRequestInterruptWindowOffset : Nat := 0
def runImmediateExitOffset : Nat := 1
def runExitReasonOffset : Nat := 8
def runExitReasonSize : Nat := 4
def runCommonOutputOffset : Nat := 12
def runReadyForInterruptInjectionOffset : Nat := 12
def runIfFlagOffset : Nat := 13
def runExitUnionOffset : Nat := 32
def runFlagsOffset : Nat := 14
def runFlagsSize : Nat := 2
def runCr8Offset : Nat := 16
def runApicBaseOffset : Nat := 24
def runValidRegsOffset : Nat := 288
def runDirtyRegsOffset : Nat := 296
def runSyncFieldSize : Nat := 8
def runRegsOffset : Nat := 304
def runSregsOffset : Nat := 448
def runEventsOffset : Nat := 760
def runSyncEnd : Nat := 824

def KVM_RUN_X86_SMM : Nat := 1
def KVM_RUN_X86_BUS_LOCK : Nat := 2
def KVM_RUN_X86_GUEST_MODE : Nat := 4
def runX86ValidFlags : Nat :=
  KVM_RUN_X86_SMM ||| KVM_RUN_X86_BUS_LOCK ||| KVM_RUN_X86_GUEST_MODE
def KVM_SYNC_X86_REGS : Nat := 1
def KVM_SYNC_X86_SREGS : Nat := 2
def KVM_SYNC_X86_EVENTS : Nat := 4
def KVM_SYNC_X86_VALID_FIELDS : Nat :=
  KVM_SYNC_X86_REGS ||| KVM_SYNC_X86_SREGS ||| KVM_SYNC_X86_EVENTS
def KVM_EXIT_UNKNOWN : Nat := 0
def KVM_EXIT_IO : Nat := 2
def KVM_EXIT_MMIO : Nat := 6
def KVM_EXIT_INTR : Nat := 10
def KVM_EXIT_SYSTEM_EVENT : Nat := 24

def runIoSizeOffset : Nat := 33
def runIoDirectionOffset : Nat := 32
def runIoPortOffset : Nat := 34
def runIoCountOffset : Nat := 36
def runIoDataOffsetOffset : Nat := 40
def runMmioPhysicalAddressOffset : Nat := 32
def runMmioDataOffset : Nat := 40
def runMmioLengthOffset : Nat := 48
def runMmioIsWriteOffset : Nat := 52
def runSystemEventTypeOffset : Nat := 32
def runSystemEventDataCountOffset : Nat := 36
def runSystemEventDataOffset : Nat := 40
def maxMmioExitBytes : Nat := 8
def systemEventDataCount : Nat := 16

def maxTssAddress : Nat := 0xffffd000

private def field (bytes : List UInt8) (offset width : Nat) : Nat :=
  littleEndian (bytes.drop offset |>.take width)

private def hostConfig : SysM LinuxUser.Kvm.HostConfig := do
  (← get).kernel.hostFacts.kvm.require .kvmRequestHostConfig

private def opaqueBytes (length : Nat) : SysM (List UInt8) := do
  let .bytes bytes ← readAnswer | throw (.input .invalid)
  if bytes.length != length then throw (.input .invalid)
  return bytes

private def scalarChoice (bound : Nat := 2 ^ 31 - 1) : SysM Nat := do
  let .value value ← readAnswer | throw (.input .invalid)
  if value > bound then throw (.input .invalid)
  return value

inductive RequestValidity where
  | valid
  | invalid

namespace RequestValidity

def toAnswers : RequestValidity → List Answer
  | .valid => [.ok]
  | .invalid => [.error Errno.EINVAL]

def read : SysM RequestValidity := do
  return if ← readSucceedsOr Errno.EINVAL then .valid else .invalid

end RequestValidity

inductive TransientAllocation where
  | allocated
  | allocationFailed

namespace TransientAllocation

def toAnswers : TransientAllocation → List Answer
  | .allocated => [.ok]
  | .allocationFailed => [.error Errno.ENOMEM]

def read : SysM TransientAllocation := do
  return if ← readSucceedsOr Errno.ENOMEM then .allocated else .allocationFailed

end TransientAllocation

private def opaqueSetter (argument : BitVec 64) (length : Nat) : SysM (BitVec 64) := do
  if (← TransientAllocation.read) matches .allocationFailed then return Errno.ENOMEM.result
  let some _ ← readUserBytes argument length | return Errno.EFAULT.result
  return 0

namespace SetSregs

inductive Rip where
  | resetVector
  | other

namespace Rip

def toAnswers : Rip → List Answer
  | .resetVector => [.flag true]
  | .other => [.flag false]

def read : SysM Rip := do
  let .flag atResetVector ← readAnswer | throw (.input .invalid)
  return if atResetVector then .resetVector else .other

end Rip

def entersResetVector (sregs : List UInt8) : Bool :=
  field sregs sregsApicBaseOffset uint64Size &&& MSR_IA32_APICBASE_BSP != 0 &&
    field sregs sregsCodeSelectorOffset uint16Size == resetCodeSelector &&
    field sregs sregsCodeBaseOffset uint64Size == resetCodeBase &&
    field sregs sregsCr0Offset uint64Size &&& X86_CR0_PE == 0

def cr4Bits : Nat :=
  [X86_CR4_VME, X86_CR4_PVI, X86_CR4_TSD, X86_CR4_DE, X86_CR4_PSE, X86_CR4_PAE, X86_CR4_MCE,
    X86_CR4_PGE, X86_CR4_PCE, X86_CR4_OSFXSR, X86_CR4_OSXMMEXCPT, X86_CR4_UMIP, X86_CR4_LA57,
    X86_CR4_VMXE, X86_CR4_FSGSBASE, X86_CR4_PCIDE, X86_CR4_OSXSAVE, X86_CR4_SMEP, X86_CR4_SMAP,
    X86_CR4_PKE, X86_CR4_CET, X86_CR4_LAM_SUP].foldl (· ||| ·) 0

def eferBits : Nat :=
  [EFER_SCE, EFER_LME, EFER_LMA, EFER_NX, EFER_SVME, EFER_LMSLE, EFER_FFXSR,
    EFER_AUTOIBRS].foldl (· ||| ·) 0

def registersValid (sregs : List UInt8) : Bool :=
  let cr0 := field sregs sregsCr0Offset uint64Size
  let cr4 := field sregs sregsCr4Offset uint64Size
  let efer := field sregs sregsEferOffset uint64Size
  let has (value bit : Nat) := value &&& bit != 0
  cr0 < 2 ^ 32 && cr4 &&& cr4Bits == cr4 && efer &&& eferBits == efer &&
    !apicBaseRefused (field sregs sregsApicBaseOffset uint64Size) && (!has cr0 X86_CR0_NW || has cr0 X86_CR0_CD) &&
    (!has cr0 X86_CR0_PG || has cr0 X86_CR0_PE) &&
    if has efer EFER_LME && has cr0 X86_CR0_PG then has cr4 X86_CR4_PAE && has efer EFER_LMA
    else !has efer EFER_LMA && field sregs sregsCodeLongOffset uint8Size == 0

end SetSregs

private def setSregs (id : KvmVcpuId) (vcpu : LinuxUser.Kvm.Vcpu) (argument : BitVec 64) :
    SysM (BitVec 64) := do
  if (← TransientAllocation.read) matches .allocationFailed then return Errno.ENOMEM.result
  let some sregs ← readUserBytes argument sregsSize | return Errno.EFAULT.result
  unless SetSregs.registersValid sregs do return Errno.EINVAL.result
  if (← RequestValidity.read) matches .invalid then return Errno.EINVAL.result
  if vcpu.waitsForInit && SetSregs.entersResetVector sregs then
    if (← SetSregs.Rip.read) matches .resetVector then
      modifyKernel fun kernel => kernel.modifyKvmVcpu id fun vcpu =>
        { vcpu with waitsForInit := false }
  return 0

namespace OpaqueGetter

structure Choice where
  bytes : List UInt8
  copied : Nat

namespace Choice

def toAnswers (choice : Choice) : List Answer :=
  [.bytes choice.bytes, .value choice.copied]

def read (length : Nat) : SysM Choice := do
  let bytes ← opaqueBytes length
  let .value copied ← readAnswer | throw (.input .invalid)
  if copied > length then throw (.input .invalid)
  return { bytes, copied }

end Choice

end OpaqueGetter

private def opaqueGetter (argument : BitVec 64) (length : Nat) : SysM (BitVec 64) := do
  let choice ← OpaqueGetter.Choice.read length
  return if ← writeUserBytesWithCount argument choice.bytes choice.copied then
    0
  else Errno.EFAULT.result

private def opaqueVcpuGetter (argument : BitVec 64) (length : Nat) : SysM (BitVec 64) := do
  if (← TransientAllocation.read) matches .allocationFailed then return Errno.ENOMEM.result
  opaqueGetter argument length

private def writeSpace (kernel : KernelData) (spaceId : AddressSpaceId) (address : Nat)
    (bytes : List UInt8) : Option KernelData := do
  let kernel := kernel.copyFilePages spaceId address bytes.length
  let space ← kernel.space? spaceId
  let backing ← space.writeBytes kernel.backing address bytes
  return { kernel with backing }

namespace CreateVm

def unsignalledInterruption : String :=
  "KVM_CREATE_VM EINTR while the caller has no deliverable signal"

inductive FailureChoice where
  | created
  | allocationFailed
  | virtualizationFailed
  | shuttingDown
  | interrupted

namespace FailureChoice

def toAnswers : FailureChoice → List Answer
  | .created => []
  | .allocationFailed => [.error Errno.ENOMEM]
  | .virtualizationFailed => [.error Errno.EIO]
  | .shuttingDown => [.error Errno.EBUSY]
  | .interrupted => [.error Errno.EINTR]

def errno? : FailureChoice → Option Errno
  | .created => none
  | .allocationFailed => some Errno.ENOMEM
  | .virtualizationFailed => some Errno.EIO
  | .shuttingDown => some Errno.EBUSY
  | .interrupted => some Errno.EINTR

def read (signalled : Bool) : SysM FailureChoice := do
  if let some error := (← peekError?) then
    if error == Errno.EINTR && !signalled then throw (.environment unsignalledInterruption)
    let choice? :=
      if error == Errno.ENOMEM then some .allocationFailed
      else if error == Errno.EIO then some .virtualizationFailed
      else if error == Errno.EBUSY then some .shuttingDown
      else if error == Errno.EINTR && signalled then some .interrupted
      else none
    if let some choice := choice? then
      let _ ← readAnswer
      return choice
  return if signalled then .interrupted else .created

end FailureChoice

end CreateVm

private def createVm (vmType : BitVec 64) : SysM (BitVec 64) := do
  if vmType != 0 then throw (.gap "KVM_CREATE_VM with a non-default VM type")
  let host ← hostConfig
  let task ← getCurrentTask
  let kernel := (← get).kernel
  let signalled := task.signalPending
  let id := kernel.kvm.nextVm
  if kernel.kvm.vms.contains id then throw (.gap "KVM VM identity collision")
  let result ← Files.createDescriptor (.driver (.kvm (.vm id)))
    (Files.OpenFlags.O_RDWR ||| Files.OpenFlags.O_CLOEXEC)
    (createObject := return (← CreateVm.FailureChoice.read signalled).errno?)
  if result.toInt < 0 then return result
  modifyKernel fun kernel =>
    let (coalescedMmioPage, kernel) := kernel.allocate 1
    let kernel := { kernel with backing := kernel.backing.clearPages coalescedMmioPage 1 }
    { kernel with drivers.kvm := {
      kernel.kvm with
      vms := kernel.kvm.vms.insert id {
        space := task.space, memorySlotAddressSpaces := host.memorySlotAddressSpaces,
        coalescedMmioPage }
      nextVm := ⟨id.val + 1⟩ } }
  return result

namespace GetSupportedCpuid

def entryFunctionOffset : Nat := 0
def entryIndexOffset : Nat := 4
def entryEbxOffset : Nat := 16
def entryEcxOffset : Nat := 20
def entryEdxOffset : Nat := 24

def checkLeafZero (entries : List UInt8) : SysM Unit := do
  let entry := entries.take cpuidEntrySize
  unless entry.length == cpuidEntrySize && field entry entryFunctionOffset uint32Size == 0 &&
      field entry entryIndexOffset uint32Size == 0 do
    throw (.input .invalid)
  let (ebx, ecx, edx) ← (← get).cpu.vendor.require .cpuidVendor
  unless field entry entryEbxOffset uint32Size == ebx.toNat &&
      field entry entryEcxOffset uint32Size == ecx.toNat &&
      field entry entryEdxOffset uint32Size == edx.toNat do
    throw (.input .invalid)

inductive Choice where
  | allocationFailed
  | tooBig
  | returned (entries : List UInt8) (entriesCopied headerCopied : Nat)

namespace Choice

def toAnswers : Choice → List Answer
  | .allocationFailed => [.error Errno.ENOMEM]
  | .tooBig => [.error Errno.E2BIG]
  | .returned entries entriesCopied headerCopied =>
    [.bytes entries, .value entriesCopied] ++
      if entriesCopied == entries.length then [.value headerCopied] else []

def read (capacity : Nat) : SysM Choice := do
  match ← readAnswer with
  | .error error =>
    if error == Errno.ENOMEM && capacity != 0 then return .allocationFailed
    else if error == Errno.E2BIG && min capacity maxCpuidEntries < maxCpuidEntries then
      return .tooBig
    else throw (.input .invalid)
  | .bytes entries =>
    if capacity == 0 then throw (.input .invalid)
    if entries.length % cpuidEntrySize != 0 then throw (.input .invalid)
    let count := entries.length / cpuidEntrySize
    if count > min capacity maxCpuidEntries then throw (.input .invalid)
    checkLeafZero entries
    let .value entriesCopied ← readAnswer | throw (.input .invalid)
    if entriesCopied > entries.length then throw (.input .invalid)
    if entriesCopied != entries.length then return .returned entries entriesCopied 0
    let .value headerCopied ← readAnswer | throw (.input .invalid)
    if headerCopied > cpuidHeaderSize then throw (.input .invalid)
    return .returned entries entriesCopied headerCopied
  | _ => throw (.input .invalid)

end Choice

end GetSupportedCpuid

private def getSupportedCpuid (argument : BitVec 64) : SysM (BitVec 64) := do
  let some header ← readUserBytes argument cpuidHeaderSize | return Errno.EFAULT.result
  let choice ← GetSupportedCpuid.Choice.read (field header cpuidCountOffset uint32Size)
  match choice with
  | .allocationFailed => return Errno.ENOMEM.result
  | .tooBig => return Errno.E2BIG.result
  | .returned entries entriesCopied headerCopied =>
    unless ← writeUserBytesWithCount (argument + cpuidHeaderSize) entries entriesCopied
        (checkFullRange := true) do
      return Errno.EFAULT.result
    let header := littleEndianBytes (entries.length / cpuidEntrySize) uint32Size ++
      header.drop uint32Size
    return if ← writeUserBytesWithCount argument header headerCopied then
      0
    else Errno.EFAULT.result

namespace GetMsrIndexList

structure Choice where
  entries : List UInt8
  headerCopied : Nat
  entriesCopied : Nat

namespace Choice

def toAnswers (capacity : Nat) (choice : Choice) : List Answer :=
  [.bytes choice.entries, .value choice.headerCopied] ++
    if choice.headerCopied == msrListHeaderSize &&
        capacity >= choice.entries.length / msrIndexSize then
      [.value choice.entriesCopied]
    else []

def read (capacity : Nat) : SysM Choice := do
  let .bytes entries ← readAnswer | throw (.input .invalid)
  if entries.length % msrIndexSize != 0 ||
      entries.length / msrIndexSize > maxMsrIndexEntries then
    throw (.input .invalid)
  let .value headerCopied ← readAnswer | throw (.input .invalid)
  if headerCopied > msrListHeaderSize then throw (.input .invalid)
  if headerCopied != msrListHeaderSize || capacity < entries.length / msrIndexSize then
    return { entries, headerCopied, entriesCopied := 0 }
  let .value entriesCopied ← readAnswer | throw (.input .invalid)
  if entriesCopied > entries.length then throw (.input .invalid)
  return { entries, headerCopied, entriesCopied }

end Choice

end GetMsrIndexList

private def getMsrIndexList (argument : BitVec 64) : SysM (BitVec 64) := do
  let some header ← readUserBytes argument msrListHeaderSize | return Errno.EFAULT.result
  let capacity := field header msrListCountOffset uint32Size
  let choice ← GetMsrIndexList.Choice.read capacity
  let required := choice.entries.length / msrIndexSize
  unless ← writeUserBytesWithCount argument
      (littleEndianBytes required msrListHeaderSize) choice.headerCopied do
    return Errno.EFAULT.result
  if capacity < required then return Errno.E2BIG.result
  let entriesAddress := argument + msrListHeaderSize
  if choice.entriesCopied % msrIndexSize == 0 &&
      !AddressSpace.isUserRange entriesAddress.toNat choice.entries.length then
    let _ ← writeUserBytesWithCount entriesAddress (choice.entries.take choice.entriesCopied)
      choice.entriesCopied
    return Errno.EFAULT.result
  return if ← writeUserBytesWithCount entriesAddress choice.entries choice.entriesCopied then 0
  else Errno.EFAULT.result

def commonCapabilities : List Nat :=
  [KVM_CAP_IRQCHIP, KVM_CAP_USER_MEMORY, KVM_CAP_SET_TSS_ADDR, KVM_CAP_EXT_CPUID, KVM_CAP_MP_STATE,
    KVM_CAP_IRQFD, KVM_CAP_IOEVENTFD, KVM_CAP_VCPU_EVENTS, KVM_CAP_DEBUGREGS, KVM_CAP_XSAVE,
    KVM_CAP_IMMEDIATE_EXIT]

private def checkExtension (vm : Option LinuxUser.Kvm.Vm) (capability : BitVec 64) :
    SysM (BitVec 64) := do
  if capability.toNat == KVM_CAP_MULTI_ADDRESS_SPACE then
    let host ← hostConfig
    if !host.smm then return 0
    if let some vm := vm then return BitVec.ofNat 64 vm.memorySlotAddressSpaces
    return BitVec.ofNat 64 host.memorySlotAddressSpaces
  if capability.toNat == KVM_CAP_MAX_VCPUS then return BitVec.ofNat 64 (← hostConfig).maxVcpus
  if capability.toNat == KVM_CAP_MAX_VCPU_ID then
    return BitVec.ofNat 64 (← hostConfig).maxVcpuIds
  if commonCapabilities.contains capability.toNat then return 1
  if [KVM_CAP_PIT2, KVM_CAP_PIT_STATE2].contains capability.toNat &&
      (← get).kernel.kvm.vms.toList.any (·.2.hasIrqchip) then
    return 1
  return BitVec.ofNat 64 (← scalarChoice)

def executeSystem (request argument : BitVec 64) : SysM (BitVec 64) := do
  if request == KVM_GET_API_VERSION then
    return if argument == 0 then KVM_API_VERSION else Errno.EINVAL.result
  if request == KVM_CREATE_VM then return ← createVm argument
  if request == KVM_CHECK_EXTENSION then return ← checkExtension none argument
  if request == KVM_GET_VCPU_MMAP_SIZE then
    if argument != 0 then return Errno.EINVAL.result
    return BitVec.ofNat 64 LinuxUser.Kvm.vcpuPagesSize
  if request == KVM_GET_SUPPORTED_CPUID then return ← getSupportedCpuid argument
  if request == KVM_GET_MSR_INDEX_LIST then return ← getMsrIndexList argument
  throw (.gap "unmodeled ioctl on the KVM system descriptor")

private def rangesOverlap (firstAddress firstLength secondAddress secondLength : Nat) : Bool :=
  firstLength != 0 && secondLength != 0 &&
    firstAddress < secondAddress + secondLength && secondAddress < firstAddress + firstLength

private def guestRangeOverlaps (memorySlots : Std.TreeMap Nat LinuxUser.Kvm.MemorySlot compare)
    (slot addressSpace guestAddress length : Nat) : Bool :=
  memorySlots.toList.any fun (otherSlot, other) =>
    otherSlot != slot && otherSlot / 2 ^ memorySlotAddressSpaceShift == addressSpace &&
      rangesOverlap guestAddress length other.guestAddress other.length

private def apicRangeOverlaps (guestAddress length : Nat) : Bool :=
  rangesOverlap guestAddress length apicGuestAddress BackingStore.pageSize

namespace SetUserMemoryRegion

inductive Change where
  | create
  | move
  | flagsOnly
  | delete

inductive Choice where
  | accepted
  | beyondMaxGfn
  | allocationFailed

namespace Choice

def toAnswers : Choice → List Answer
  | .accepted => [.ok]
  | .beyondMaxGfn => [.error Errno.EINVAL]
  | .allocationFailed => [.error Errno.ENOMEM]

def read (change : Change) (guestEnd : Nat) : SysM Choice := do
  let checksMaxGfn := match change with
    | .create | .move => true
    | .flagsOnly | .delete => false
  match ← readAnswer with
  | .ok =>
    if checksMaxGfn && guestEnd > 2 ^ X86.UserProcess.IdentityMap.maxPhysicalBits then
      return .beyondMaxGfn
    return .accepted
  | .error error =>
    let beyondEveryHost := guestEnd > 2 ^ X86.UserProcess.IdentityMap.maxPhysicalBits
    if checksMaxGfn && error == Errno.EINVAL && !beyondEveryHost then return .beyondMaxGfn
    if error == Errno.ENOMEM then return .allocationFailed
    throw (.input .invalid)
  | _ => throw (.input .invalid)

end Choice

end SetUserMemoryRegion

private def setUserMemoryRegion (vmId : KvmVmId) (vm : LinuxUser.Kvm.Vm) (argument : BitVec 64) :
    SysM (BitVec 64) := do
  let some bytes ← readUserBytes argument userMemoryRegionSize | return Errno.EFAULT.result
  let slot := field bytes userMemoryRegionSlotOffset uint32Size
  let flags := field bytes userMemoryRegionFlagsOffset uint32Size
  let guestAddress := field bytes userMemoryRegionGuestAddressOffset uint64Size
  let length := field bytes userMemoryRegionLengthOffset uint64Size
  let userspaceAddress := field bytes userMemoryRegionAddressOffset uint64Size
  let addressSpace := slot / 2 ^ memorySlotAddressSpaceShift
  let slotId := slot % 2 ^ memorySlotAddressSpaceShift
  if flags &&& (KVM_MEM_LOG_DIRTY_PAGES ||| KVM_MEM_READONLY) != flags then
    return Errno.EINVAL.result
  if slotId ≥ maxUserMemorySlots then return Errno.EINVAL.result
  if length % BackingStore.pageSize != 0 then return Errno.EINVAL.result
  if guestAddress % BackingStore.pageSize != 0 then return Errno.EINVAL.result
  if userspaceAddress % BackingStore.pageSize != 0 then return Errno.EINVAL.result
  if !AddressSpace.isUserRange userspaceAddress length then return Errno.EINVAL.result
  if addressSpace ≥ vm.memorySlotAddressSpaces then return Errno.EINVAL.result
  if guestAddress + length ≥ 2 ^ 64 then return Errno.EINVAL.result
  let pages := length / BackingStore.pageSize
  if pages > maxMemoryRegionPages then return Errno.EINVAL.result
  let old := vm.memorySlots.get? slot
  if length == 0 then
    let some old := old | return Errno.EINVAL.result
    if old.length == 0 then return Errno.EINVAL.result
    match ← SetUserMemoryRegion.Choice.read .delete 0 with
    | .accepted =>
      modifyKernel fun kernel => kernel.modifyKvmVm vmId fun vm =>
        { vm with memorySlots := (vm.memorySlots.erase slot) }
      return 0
    | .beyondMaxGfn => return Errno.EINVAL.result
    | .allocationFailed => return Errno.ENOMEM.result
  let old := old.filter fun memorySlot => memorySlot.length != 0
  let readOnly := flags &&& KVM_MEM_READONLY != 0
  let logsDirtyPages := flags &&& KVM_MEM_LOG_DIRTY_PAGES != 0
  let mut change : SetUserMemoryRegion.Change := .create
  if let some old := old then
    if userspaceAddress != old.userspaceAddress || length != old.length ||
        readOnly != old.readOnly then
      return Errno.EINVAL.result
    if guestAddress != old.guestAddress then change := .move
    else if logsDirtyPages != old.logsDirtyPages then change := .flagsOnly
    else return 0
  let changesGuestRange := match change with
    | .create | .move => true
    | .flagsOnly | .delete => false
  if changesGuestRange &&
      (guestRangeOverlaps vm.memorySlots slot addressSpace guestAddress length ||
        (addressSpace < vm.apicSlotCount && apicRangeOverlaps guestAddress length)) then
    return Errno.EEXIST.result
  match ← SetUserMemoryRegion.Choice.read change (guestAddress + length) with
  | .accepted =>
    let memorySlot : LinuxUser.Kvm.MemorySlot := {
      guestAddress, userspaceAddress, length, readOnly, logsDirtyPages }
    modifyKernel fun kernel => kernel.modifyKvmVm vmId fun vm => { vm with memorySlots :=
      (vm.memorySlots.insert slot memorySlot) }
    return 0
  | .beyondMaxGfn => return Errno.EINVAL.result
  | .allocationFailed => return Errno.ENOMEM.result

namespace CreateVcpu

inductive ApicAccessChoice where
  | absent
  | allocationFailed
  | installed (address : Nat)

namespace ApicAccessChoice

def toAnswers : ApicAccessChoice → List Answer
  | .absent => [.flag false]
  | .allocationFailed => [.flag true, .error Errno.ENOMEM]
  | .installed address => [.flag true, .ok, .value address]

def read : SysM ApicAccessChoice := do
  let .flag needed ← readAnswer | throw (.input .invalid)
  if !needed then return .absent
  if !(← readSucceedsOr Errno.ENOMEM) then return .allocationFailed
  return .installed (← scalarChoice AddressSpace.userAddressLimit)

end ApicAccessChoice

end CreateVcpu

private def mapApicAccess (vm : LinuxUser.Kvm.Vm) (apicAccess : Nat) : SysM Unit := do
  let floor := (← get).kernel.placementFloor
  if apicAccess % BackingStore.pageSize != 0 || apicAccess < floor ||
      !AddressSpace.isUserRange apicAccess BackingStore.pageSize then throw (.input .invalid)
  let space ← getAddressSpace
  if !(decide (space.Unmapped (apicAccess / BackingStore.pageSize) 1)) then
    throw (.input .invalid)
  modifyKernel fun kernel =>
    let (page, kernel) := kernel.allocate 1
    let kernel := { kernel with backing := kernel.backing.clearPages page 1 }
    kernel.modifySpace vm.space fun space => space.mapPages
      (apicAccess / BackingStore.pageSize) page 1 { read := true, write := true } .sharedAnonymous

private def installApicSlots (vm : LinuxUser.Kvm.Vm) : SysM (Nat × Option Errno) := do
  let mut installed := 0
  for addressSpace in List.range vm.memorySlotAddressSpaces do
    if vm.memorySlots.toList.any fun (slot, memorySlot) =>
        slot / 2 ^ memorySlotAddressSpaceShift == addressSpace &&
          apicRangeOverlaps memorySlot.guestAddress memorySlot.length then
      return (installed, some Errno.EEXIST)
    if (← TransientAllocation.read) matches .allocationFailed then
      return (installed, some Errno.ENOMEM)
    installed := installed + 1
  return (installed, none)

private def createVcpu (vmId : KvmVmId) (vm : LinuxUser.Kvm.Vm) (vcpuId : BitVec 64) :
    SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let host ← hostConfig
  if vcpuId.toNat ≥ host.maxVcpuIds then return Errno.EINVAL.result
  let siblings := kernel.kvm.vcpus.toList.filter fun (_, vcpu) => vcpu.vm == vmId
  if siblings.length ≥ host.maxVcpus then return Errno.EINVAL.result
  let id := kernel.kvm.nextVcpu
  if kernel.kvm.vcpus.contains id then throw (.gap "KVM vCPU identity collision")
  if (← TransientAllocation.read) matches .allocationFailed then return Errno.ENOMEM.result
  if vm.hasIrqchip && !vm.apicAccessInhibited &&
      vm.apicSlotCount != vm.memorySlotAddressSpaces then
    if vm.apicSlotCount != 0 then return Errno.EEXIST.result
    match ← CreateVcpu.ApicAccessChoice.read with
    | .absent => pure ()
    | .allocationFailed => return Errno.ENOMEM.result
    | .installed apicAccess =>
      mapApicAccess vm apicAccess
      let (slotCount, error) ← installApicSlots vm
      if slotCount != 0 then
        modifyKernel fun kernel => kernel.modifyKvmVm vmId fun vm =>
          { vm with apicAccessAddress := some apicAccess, apicSlotCount := slotCount }
      if let some error := error then return error.result
  if (← TransientAllocation.read) matches .allocationFailed then return Errno.ENOMEM.result
  if siblings.any fun (_, vcpu) => vcpu.vcpuId == vcpuId.toNat then return Errno.EEXIST.result
  let result ← Files.createDescriptor (.driver (.kvm (.vcpu id)))
    (Files.OpenFlags.O_RDWR ||| Files.OpenFlags.O_CLOEXEC)
  if result.toInt < 0 then return result
  modifyKernel fun kernel =>
    let (firstPage, kernel) := kernel.allocate LinuxUser.Kvm.vcpuOwnPageCount
    let kernel := { kernel with
      backing := kernel.backing.clearPages firstPage LinuxUser.Kvm.vcpuOwnPageCount }
    { kernel with drivers.kvm := {
      kernel.kvm with
      vcpus := kernel.kvm.vcpus.insert id {
        vm := vmId, vcpuId := vcpuId.toNat, firstPage
        waitsForInit := vm.hasIrqchip && vcpuId.toNat != bootVcpuId }
      nextVcpu := ⟨id.val + 1⟩ } }
  return result

inductive IoapicSupport where
  | present
  | absent

namespace IoapicSupport

def toAnswers : IoapicSupport → List Answer
  | .present => [.ok]
  | .absent => [.error Errno.ENOTTY]

def read : SysM IoapicSupport := do
  return if ← readSucceedsOr Errno.ENOTTY then .present else .absent

end IoapicSupport

namespace CreateIrqchip

inductive Choice where
  | created
  | allocationFailed

namespace Choice

def toAnswers : Choice → List Answer
  | .created => [.ok]
  | .allocationFailed => [.error Errno.ENOMEM]

def read : SysM Choice := do
  return if ← readSucceedsOr Errno.ENOMEM then .created else .allocationFailed

end Choice

end CreateIrqchip

private def createIrqchip (vmId : KvmVmId) (vm : LinuxUser.Kvm.Vm) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  if vm.hasIrqchip then return Errno.EEXIST.result
  if (← IoapicSupport.read) matches .absent then return Errno.ENOTTY.result
  if kernel.kvm.vcpus.toList.any fun (_, vcpu) => vcpu.vm == vmId then
    return Errno.EINVAL.result
  match ← CreateIrqchip.Choice.read with
  | .allocationFailed => return Errno.ENOMEM.result
  | .created =>
    modifyKernel fun kernel => kernel.modifyKvmVm vmId fun vm => { vm with hasIrqchip := true }
    return 0

private def createPit (vmId : KvmVmId) (vm : LinuxUser.Kvm.Vm) (argument : BitVec 64) :
    SysM (BitVec 64) := do
  if !vm.hasIrqchip then
    if (← IoapicSupport.read) matches .absent then
      return Errno.ENOTTY.result
  let some _ ← readUserBytes argument pitConfigSize | return Errno.EFAULT.result
  if vm.hasPit then return Errno.EEXIST.result
  if !vm.hasIrqchip then return Errno.ENOENT.result
  match ← TransientAllocation.read with
  | .allocationFailed => return Errno.ENOMEM.result
  | .allocated =>
    modifyKernel fun kernel => kernel.modifyKvmVm vmId fun vm => { vm with hasPit := true }
    return 0

private def registerIrqfd (vmId : KvmVmId) (vm : LinuxUser.Kvm.Vm) (argument : BitVec 64) :
    SysM (BitVec 64) := do
  let some bytes ← readUserBytes argument irqfdSize | return Errno.EFAULT.result
  let descriptor := field bytes irqfdDescriptorOffset uint32Size
  let gsi := field bytes irqfdGsiOffset uint32Size
  let flags := field bytes irqfdFlagsOffset uint32Size
  if flags &&& (KVM_IRQFD_FLAG_DEASSIGN ||| KVM_IRQFD_FLAG_RESAMPLE) != flags then
    return Errno.EINVAL.result
  if flags &&& KVM_IRQFD_FLAG_DEASSIGN != 0 then throw (.gap "KVM_IRQFD deassignment")
  let kernel := (← get).kernel
  if !vm.hasIrqchip then return Errno.EINVAL.result
  match ← TransientAllocation.read with
  | .allocationFailed => return Errno.ENOMEM.result
  | .allocated => pure ()
  let table ← getFileTable
  let some context ← Files.descriptorContext? kernel table descriptor
    | return Errno.EBADF.result
  match context.openFile.target.testEventfd with
  | .is _ =>
    if flags &&& KVM_IRQFD_FLAG_RESAMPLE != 0 then throw (.gap "KVM_IRQFD resampling")
    if kernel.eventfdHasIrqfd context.entry.openFileId then return Errno.EBUSY.result
    let registration : LinuxUser.Kvm.IrqfdRegistration := {
      openFileId := context.entry.openFileId, gsi }
    modifyKernel fun kernel => kernel.modifyKvmVm vmId fun vm =>
      { vm with irqfdRegistrations := registration :: vm.irqfdRegistrations }
    return 0
  | .isNot => return Errno.EINVAL.result
  | .unknown => throw (.gap "KVM_IRQFD on a descriptor outside the model")

namespace Ioeventfd

def failureErrnos : List Errno :=
  [Errno.EINVAL, Errno.ENOMEM, Errno.EEXIST, Errno.ENOENT, Errno.ENOSPC]

inductive Choice where
  | admitted
  | failed (error : Errno)

namespace Choice

def toAnswers : Choice → List Answer
  | .admitted => [.value 0]
  | .failed error => [.error error]

def read : SysM Choice := do
  match ← readAnswer with
  | .value 0 => return .admitted
  | .error error =>
    if !failureErrnos.contains error then throw (.input .invalid)
    return .failed error
  | _ => throw (.input .invalid)

end Choice

end Ioeventfd

private def ioeventfd (vmId : KvmVmId) (argument : BitVec 64) : SysM (BitVec 64) := do
  let some bytes ← readUserBytes argument ioeventfdSize | return Errno.EFAULT.result
  match ← Ioeventfd.Choice.read with
  | .failed error => return error.result
  | .admitted => pure ()
  let descriptor := field bytes ioeventfdDescriptorOffset uint32Size
  let some (eventfd, openFile) ← Files.openDescription? (BitVec.ofNat 32 descriptor)
    | return Errno.EBADF.result
  match openFile.target.testEventfd with
  | .is _ => pure ()
  | .isNot => return Errno.EINVAL.result
  | .unknown => throw (.gap "KVM_IOEVENTFD on a descriptor outside the model")
  let deassigns := field bytes ioeventfdFlagsOffset uint32Size &&& KVM_IOEVENTFD_FLAG_DEASSIGN != 0
  modifyKernel fun kernel => kernel.modifyKvmVm vmId fun vm => { vm with
    ioeventfds := if deassigns then vm.ioeventfds.erase eventfd else vm.ioeventfds ++ [eventfd] }
  return 0

private def setTssAddr (argument : BitVec 64) : SysM (BitVec 64) :=
  pure <| if argument.toNat > maxTssAddress then Errno.EINVAL.result else 0

def executeVm (vmId : KvmVmId) (request argument : BitVec 64) : SysM (BitVec 64) := do
  let task ← getCurrentTask
  let kernel := (← get).kernel
  let some object := kernel.kvmVm? vmId | throw .kvmVmMissing
  if task.space != object.space then return Errno.EIO.result
  if request == KVM_CHECK_EXTENSION then return ← checkExtension object argument
  if request == KVM_CREATE_VCPU then return ← createVcpu vmId object argument
  if request == KVM_SET_USER_MEMORY_REGION then return ← setUserMemoryRegion vmId object argument
  if request == KVM_SET_TSS_ADDR then return ← setTssAddr argument
  if request == KVM_CREATE_IRQCHIP then return ← createIrqchip vmId object
  if request == KVM_IRQFD then return ← registerIrqfd vmId object argument
  if request == KVM_IOEVENTFD then return ← ioeventfd vmId argument
  if request == KVM_CREATE_PIT2 then return ← createPit vmId object argument
  throw (.gap "unmodeled ioctl on a KVM VM descriptor")

namespace SetCpuid

def failureErrnos (count : Nat) : List Errno :=
  (if count == 0 then [] else [Errno.ENOMEM]) ++ [Errno.EINVAL, Errno.EPERM, Errno.EFAULT]

def mayFailWith (count : Nat) (error : Errno) : Bool := (failureErrnos count).contains error

inductive Choice (count : Nat) where
  | installed
  | failed (error : Errno) (allowed : mayFailWith count error = true)
  deriving DecidableEq

def Choice.toAnswers {count : Nat} : Choice count → List Answer
  | .installed => [.ok]
  | .failed error _ => [.error error]

def Choice.read (count : Nat) : SysM (Choice count) := do
  match ← readAnswer with
  | .ok => return .installed
  | .error error =>
    if allowed : mayFailWith count error = true then return .failed error allowed
    throw (.input .invalid)
  | _ => throw (.input .invalid)

end SetCpuid

private def setCpuid (argument : BitVec 64) : SysM (BitVec 64) := do
  let some header ← readUserBytes argument cpuidHeaderSize | return Errno.EFAULT.result
  let count := field header cpuidCountOffset uint32Size
  if count > maxCpuidEntries then return Errno.E2BIG.result
  if count != 0 then
    if (← TransientAllocation.read) matches .allocationFailed then return Errno.ENOMEM.result
  let some _ ← readUserBytes (argument + cpuidHeaderSize) (cpuidEntrySize * count)
    | return Errno.EFAULT.result
  match ← SetCpuid.Choice.read count with
  | .installed => return 0
  | .failed error _ => return error.result

namespace SetMsrs

def writeRefused (index value : Nat) : Bool :=
  if [MSR_LSTAR, MSR_CSTAR, MSR_FS_BASE, MSR_GS_BASE, MSR_KERNEL_GS_BASE].contains index then
    let half := 2 ^ (fiveLevelLinearAddressWidth - 1)
    !(value < half || value ≥ 2 ^ 64 - half)
  else if index == MSR_IA32_APICBASE then apicBaseRefused value
  else if index == MSR_MTRRdefType then
    let writable := MTRR_DEF_TYPE_E ||| MTRR_DEF_TYPE_FE ||| MTRR_DEF_TYPE_TYPE
    !(value &&& writable == value && validMtrrTypes.contains (value &&& MTRR_DEF_TYPE_TYPE))
  else false

def canProcess (entries : List UInt8) (processed : Nat) : Bool :=
  (List.range processed).all fun entry => !writeRefused
    (field entries (msrEntrySize * entry + msrEntryIndexOffset) uint32Size)
    (field entries (msrEntrySize * entry + msrEntryDataOffset) uint64Size)

structure Processed (entries : List UInt8) (count : Nat) where
  value : Nat
  allowed : value ≤ count ∧ canProcess entries value = true
  deriving DecidableEq

def Processed.toAnswers {entries : List UInt8} {count : Nat} (processed : Processed entries count) :
    List Answer :=
  [.value processed.value]

def Processed.read (entries : List UInt8) (count : Nat) : SysM (Processed entries count) := do
  let .value value ← readAnswer | throw (.input .invalid)
  if allowed : value ≤ count ∧ canProcess entries value = true then return ⟨value, allowed⟩
  throw (.input .invalid)

end SetMsrs

private def setMsrs (argument : BitVec 64) : SysM (BitVec 64) := do
  let some header ← readUserBytes argument msrsHeaderSize | return Errno.EFAULT.result
  let count := field header msrsCountOffset uint32Size
  if count >= maxMsrEntries then return Errno.E2BIG.result
  if count != 0 then
    if (← TransientAllocation.read) matches .allocationFailed then return Errno.ENOMEM.result
  let some entries ← readUserBytes (argument + msrsHeaderSize) (msrEntrySize * count)
    | return Errno.EFAULT.result
  let processed := (← SetMsrs.Processed.read entries count).value
  if (List.range processed).any fun entry =>
      guestWritingMsrs.contains
        (field entries (msrEntrySize * entry + msrEntryIndexOffset) uint32Size) then
    throw (.gap "KVM_SET_MSRS on an MSR whose write stores into guest memory")
  return BitVec.ofNat 64 processed

private def memorySlotContains (memorySlot : LinuxUser.Kvm.MemorySlot) (address : Nat) : Bool :=
  memorySlot.userspaceAddress ≤ address &&
    address - memorySlot.userspaceAddress < memorySlot.length && !memorySlot.readOnly

def applyGuestStore (tid : Tid) (vm : LinuxUser.Kvm.Vm) (address : Nat) (bytes : List UInt8) :
    SysM Unit := do
  if !(List.range bytes.length).all fun offset =>
      vm.memorySlots.toList.any (memorySlotContains ·.2 (address + offset)) then
    throw (.input .invalid)
  let kernel := (← get).kernel
  if (kernel.pastEndStop? vm.space .write address bytes.length).isSome then
    throw (.gap KernelData.pastEndGapReason)
  let some kernel := writeSpace kernel vm.space address bytes
    | throw (.input .invalid)
  setKernel kernel
  modify fun context =>
    { context with events := context.events ++ [.guestStore tid vm.space address bytes] }

private def validRunImage (bytes : List UInt8) : Bool :=
  let reason := field bytes runExitReasonOffset runExitReasonSize
  if field bytes runFlagsOffset runFlagsSize &&& runX86ValidFlags !=
      field bytes runFlagsOffset runFlagsSize then false
  else if reason == KVM_EXIT_IO then
    let size := field bytes runIoSizeOffset uint8Size
    let count := field bytes runIoCountOffset uint32Size
    field bytes runIoDataOffsetOffset uint64Size == BackingStore.pageSize &&
      (size == 1 || size == 2 || size == 4) && size * count ≤ BackingStore.pageSize
  else if reason == KVM_EXIT_MMIO then
    field bytes runMmioLengthOffset uint32Size ≤ maxMmioExitBytes
  else if reason == KVM_EXIT_SYSTEM_EVENT then
    field bytes runSystemEventDataCountOffset uint32Size ≤ systemEventDataCount
  else true

private def preserveUserspaceFields (old fresh : List UInt8) : List UInt8 :=
  fresh.zipIdx.map fun (byte, index) =>
    if index == runRequestInterruptWindowOffset || index == runImmediateExitOffset ||
        (runValidRegsOffset ≤ index && index < runRegsOffset) then
      old[index]?.getD 0
    else byte

private def selectedSyncOutput (validRegs index : Nat) : Bool :=
  (validRegs &&& KVM_SYNC_X86_REGS != 0 && runRegsOffset ≤ index && index < runSregsOffset) ||
    (validRegs &&& KVM_SYNC_X86_SREGS != 0 &&
      runSregsOffset ≤ index && index < runEventsOffset) ||
    (validRegs &&& KVM_SYNC_X86_EVENTS != 0 && runEventsOffset ≤ index && index < runSyncEnd)

private def preserveStaleRunFields (old fresh : List UInt8) (signal : Bool) : List UInt8 :=
  let validRegs := field old runValidRegsOffset runSyncFieldSize
  fresh.zipIdx.map fun (byte, index) =>
    if (signal && runExitReasonOffset ≤ index && index < runCommonOutputOffset) ||
        (runCommonOutputOffset ≤ index && index < runExitUnionOffset) ||
        selectedSyncOutput validRegs index then byte
    else old[index]?.getD 0

private def preserveFailedRunFields (old fresh : List UInt8) : List UInt8 :=
  let validRegs := field old runValidRegsOffset runSyncFieldSize
  fresh.zipIdx.map fun (byte, index) =>
    if (runExitReasonOffset ≤ index && index < runValidRegsOffset) ||
        selectedSyncOutput validRegs index then byte
    else old[index]?.getD 0

private def clearDirtyRegs (old : List UInt8) : List UInt8 :=
  old.zipIdx.map fun (byte, index) =>
    if runDirtyRegsOffset ≤ index && index < runRegsOffset then 0 else byte

private def rejectedDirtyRegs (dirtyRegs : Nat) (hasIrqchip : Bool) : List Nat :=
  (if dirtyRegs &&& KVM_SYNC_X86_SREGS != 0 then
      [dirtyRegs &&& (KVM_SYNC_X86_SREGS ||| KVM_SYNC_X86_EVENTS)]
    else []) ++
  (if dirtyRegs &&& KVM_SYNC_X86_EVENTS != 0 then [KVM_SYNC_X86_EVENTS] else []) ++
  (if hasIrqchip then [] else [0])

private def withDirtyRegs (old image : List UInt8) : List UInt8 :=
  old.zipIdx.map fun (byte, index) =>
    if runDirtyRegsOffset ≤ index && index < runRegsOffset then image[index]?.getD 0 else byte

namespace Run

def unmodeledRecoveryTaskFailure : String :=
  "a recovery-task failure only sched_ext or an inherited perf event returns"

def unmodeledFailure : String := "KVM_RUN failure errno outside EFAULT, ENOMEM and ENOSPC"

inductive RecoveryTaskChoice where
  | started
  | allocationFailed
  | taskLimit
  | pidNamespaceMismatch

namespace RecoveryTaskChoice

def toAnswers : RecoveryTaskChoice → List Answer
  | .started => []
  | .allocationFailed => [.error Errno.ENOMEM]
  | .taskLimit => [.error Errno.EAGAIN]
  | .pidNamespaceMismatch => [.error Errno.EINVAL]

def read : SysM RecoveryTaskChoice := do
  let some error ← peekError? | return .started
  let _ ← readAnswer
  if error == Errno.ENOMEM then return .allocationFailed
  if error == Errno.EAGAIN then return .taskLimit
  if error == Errno.EINVAL then return .pidNamespaceMismatch
  throw (.environment unmodeledRecoveryTaskFailure)

end RecoveryTaskChoice

structure GuestStore where
  address : Nat
  bytes : List UInt8

namespace GuestStore

def toAnswers (store : GuestStore) : List Answer := [.value store.address, .bytes store.bytes]

def read : SysM GuestStore := do
  let .value address ← readAnswer | throw (.input .invalid)
  let .bytes bytes ← readAnswer | throw (.input .invalid)
  if bytes.isEmpty then throw (.input .invalid)
  return { address, bytes }

end GuestStore

structure IoeventfdSignal where
  eventfd : OpenFileId
  count : Nat

namespace IoeventfdSignal

def toAnswers (signal : IoeventfdSignal) : List Answer :=
  [.value signal.eventfd, .value signal.count]

def read (vm : LinuxUser.Kvm.Vm) : SysM IoeventfdSignal := do
  let .value eventfd ← readAnswer | throw (.input .invalid)
  let .value count ← readAnswer | throw (.input .invalid)
  if !vm.ioeventfds.contains eventfd || count == 0 then throw (.input .invalid)
  return { eventfd, count }

def next (answers : List Answer) : Bool := answers matches .value _ :: .value _ :: _

end IoeventfdSignal

def failureErrnos : List Errno := [Errno.EFAULT, Errno.ENOMEM, Errno.ENOSPC]

private def checkedImage (image : List UInt8) (allowedFlags : Nat) (checkExit : Bool) : Bool :=
  image.length == LinuxUser.Kvm.runImageSize &&
    field image runFlagsOffset runFlagsSize &&& allowedFlags ==
      field image runFlagsOffset runFlagsSize &&
    (!checkExit || validRunImage image)

private def readImage (allowedFlags : Nat) (checkExit : Bool) : SysM (List UInt8) := do
  let .bytes image ← readAnswer | throw (.input .invalid)
  if !checkedImage image allowedFlags checkExit then throw (.input .invalid)
  return image

inductive Completion where
  | interrupted (signal : Bool) (image : List UInt8)
  | failed (error : Errno) (image : List UInt8)
  | exited (image : List UInt8)

namespace Completion

def toAnswers : Completion → List Answer
  | .interrupted signal image => [.flag false, .flag signal, .bytes image]
  | .failed error image => [.flag false, .error error, .bytes image]
  | .exited image => [.flag true, .bytes image]

def read : SysM Completion := do
  let .flag didExit ← readAnswer | throw (.input .invalid)
  if didExit then return .exited (← readImage runX86ValidFlags true)
  match ← readAnswer with
  | .flag signal =>
    let image ← readImage (KVM_RUN_X86_SMM ||| KVM_RUN_X86_GUEST_MODE) false
    if signal && field image runExitReasonOffset runExitReasonSize != KVM_EXIT_INTR then
      throw (.input .invalid)
    return .interrupted signal image
  | .error error =>
    if error == Errno.EINTR then throw (.input .invalid)
    if !failureErrnos.contains error then
      throw (.environment unmodeledFailure)
    return .failed error (← readImage (KVM_RUN_X86_SMM ||| KVM_RUN_X86_GUEST_MODE) false)
  | _ => throw (.input .invalid)

end Completion

def unsignalledInterruption : String :=
  "KVM_RUN EINTR with KVM_EXIT_INTR while the caller has no deliverable signal"

inductive EntryChoice where
  | rejected (image : List UInt8)
  | completed (stores : List GuestStore) (signals : List IoeventfdSignal) (completion : Completion)
  | entered (stores : List GuestStore)

namespace EntryChoice

private def storeAnswers (stores : List GuestStore) : List Answer :=
  [.value stores.length] ++ stores.flatMap GuestStore.toAnswers

def toAnswers : EntryChoice → List Answer
  | .rejected image => [.bytes image]
  | .completed stores signals completion =>
    [.flag false] ++ storeAnswers stores ++ [.value signals.length] ++
      signals.flatMap IoeventfdSignal.toAnswers ++ completion.toAnswers
  | .entered stores => [.flag true] ++ storeAnswers stores

private def readStores : Nat → SysM (List GuestStore)
  | 0 => return []
  | count + 1 => return (← GuestStore.read) :: (← readStores count)

private def readSignals (vm : LinuxUser.Kvm.Vm) : Nat → SysM (List IoeventfdSignal)
  | 0 => return []
  | count + 1 => return (← IoeventfdSignal.read vm) :: (← readSignals vm count)

def read (vm : LinuxUser.Kvm.Vm) (invalidSyncFields wantsToRun signalled : Bool)
    (sregsValid : Bool) (dirtyRegs : Nat) : SysM EntryChoice := do
  let sregsRefused := dirtyRegs &&& KVM_SYNC_X86_SREGS != 0 && !sregsValid
  let answer ← readAnswer
  if let .bytes image := answer then
    if !checkedImage image (KVM_RUN_X86_SMM ||| KVM_RUN_X86_GUEST_MODE) false then
      throw (.input .invalid)
    let left := field image runDirtyRegsOffset runSyncFieldSize
    if !invalidSyncFields && !(rejectedDirtyRegs dirtyRegs vm.hasIrqchip).contains left then
      throw (.input .invalid)
    if !invalidSyncFields && sregsRefused &&
        left != dirtyRegs &&& (KVM_SYNC_X86_SREGS ||| KVM_SYNC_X86_EVENTS) then
      throw (.input .invalid)
    return .rejected image
  let .flag entersGuest := answer | throw (.input .invalid)
  if invalidSyncFields || sregsRefused then throw (.input .invalid)
  let .value count ← readAnswer | throw (.input .invalid)
  let maxStores := vm.memorySlots.toList.foldl (fun total (_, memorySlot) =>
    if memorySlot.readOnly then total else total + memorySlot.length) 0
  if count > maxStores then throw (.input .invalid)
  let stores ← readStores count
  if entersGuest then
    if !wantsToRun || signalled then throw (.input .invalid)
    return .entered stores
  let .value signalCount ← readAnswer | throw (.input .invalid)
  let signals ← readSignals vm signalCount
  let completion ← Completion.read
  if let .interrupted signal _ := completion then
    if signal != wantsToRun then throw (.input .invalid)
    if signal && !signalled then throw (.environment unsignalledInterruption)
  return .completed stores signals completion

end EntryChoice

inductive ResumeChoice where
  | store (store : GuestStore)
  | signal (signal : IoeventfdSignal)
  | complete (completion : Completion)

namespace ResumeChoice

def toAnswers : ResumeChoice → List Answer
  | .store guestStore => guestStore.toAnswers
  | .signal writes => writes.toAnswers
  | .complete completion => completion.toAnswers

def read (vm : LinuxUser.Kvm.Vm) : SysM ResumeChoice := do
  let ahead ← peekAnswers 2
  if IoeventfdSignal.next ahead then return .signal (← IoeventfdSignal.read vm)
  if let .value _ :: _ := ahead then return .store (← GuestStore.read)
  return .complete (← Completion.read)

end ResumeChoice

inductive ApicAccessChoice where
  | retained
  | removed

namespace ApicAccessChoice

def toAnswers : ApicAccessChoice → List Answer
  | .retained => [.flag false]
  | .removed => [.flag true]

def read : SysM ApicAccessChoice := do
  let .flag wasRemoved ← readAnswer | throw (.input .invalid)
  return if wasRemoved then .removed else .retained

end ApicAccessChoice

structure InitWake where
  signal : Bool
  accepted : Bool
  image : List UInt8

namespace InitWake

def toAnswers (wake : InitWake) : List Answer :=
  [.flag wake.signal, .flag wake.accepted, .bytes wake.image]

def read (signalled : Bool) : SysM InitWake := do
  let .flag signal ← readAnswer | throw (.input .invalid)
  let .flag accepted ← readAnswer | throw (.input .invalid)
  let image ← readImage (KVM_RUN_X86_SMM ||| KVM_RUN_X86_GUEST_MODE) false
  if signal && field image runExitReasonOffset runExitReasonSize != KVM_EXIT_INTR then
    throw (.input .invalid)
  if signalled && !signal then throw (.input .invalid)
  if signal && !signalled then throw (.environment unsignalledInterruption)
  return { signal, accepted, image }

end InitWake

end Run

private def applyGuestStores (tid : Tid) (vm : LinuxUser.Kvm.Vm) (stores : List Run.GuestStore) :
    SysM Unit :=
  for store in stores do
    applyGuestStore tid vm store.address store.bytes

private def applyIoeventfdSignal (signal : Run.IoeventfdSignal) : SysM Unit :=
  modifyKernel (·.signalEventfd signal.eventfd signal.count)

private def removeApicAccess (vmId : KvmVmId) (space : AddressSpaceId) (apicAccess : Nat) :
    SysM Unit :=
  modifyKernel fun kernel =>
    (kernel.unmapPages space (apicAccess / BackingStore.pageSize) 1).modifyKvmVm vmId
      fun vm => { vm with
        apicAccessAddress := none, apicSlotCount := 0, apicAccessInhibited := true }

private def readRun (vcpu : LinuxUser.Kvm.Vcpu) : SysM (List UInt8) := do
  let backing := (← get).kernel.backing
  return (List.range LinuxUser.Kvm.runImageSize).map (backing.read vcpu.firstPage ·)

private def writeRun (vcpu : LinuxUser.Kvm.Vcpu) (bytes : List UInt8) : SysM Unit :=
  modifyKernel fun kernel => { kernel with
    backing := bytes.zipIdx.foldl (fun backing (byte, offset) =>
      backing.write vcpu.firstPage offset byte) kernel.backing }

private def complete (vcpu : LinuxUser.Kvm.Vcpu) (completion : Run.Completion) :
    SysM (BitVec 64) := do
  let old ← readRun vcpu
  let (result, installed) := match completion with
    | .interrupted signal image => (Errno.EINTR.result, preserveStaleRunFields old image signal)
    | .failed error image => (error.result, preserveFailedRunFields old image)
    | .exited image => (0, preserveUserspaceFields old image)
  writeRun vcpu installed
  return result

private def wakeFromInitWait (id : KvmVcpuId) (vcpu : LinuxUser.Kvm.Vcpu)
    (wake : Run.InitWake) : SysM (BitVec 64) := do
  writeRun vcpu (preserveStaleRunFields (← readRun vcpu) wake.image wake.signal)
  if wake.accepted then
    modifyKernel fun kernel => kernel.modifyKvmVcpu id fun vcpu =>
      { vcpu with waitsForInit := false }
  return if wake.signal then Errno.EINTR.result else Errno.EAGAIN.result

private def runAwaitingInit (id : KvmVcpuId) (vcpu : LinuxUser.Kvm.Vcpu) (signalled : Bool) :
    SysM Outcome := do
  let old ← readRun vcpu
  if field old runImmediateExitOffset uint8Size != 0 then
    let image ← Run.readImage (KVM_RUN_X86_SMM ||| KVM_RUN_X86_GUEST_MODE) false
    writeRun vcpu (preserveStaleRunFields old image false)
    return .returns Errno.EINTR.result
  if signalled then
    return .returns (← wakeFromInitWait id vcpu (← Run.InitWake.read signalled))
  block (.driver (.kvmRun id))

private def runVcpu (id : KvmVcpuId) (vcpu : LinuxUser.Kvm.Vcpu) (vm : LinuxUser.Kvm.Vm) :
    SysM Outcome := do
  let signalled := (← getCurrentTask).signalPending
  if !vm.nxRecoveryStarted then
    if signalled then
      throw (.gap "a VM's first KVM_RUN with a deliverable signal, which Linux restarts")
    match ← Run.RecoveryTaskChoice.read with
    | .allocationFailed => return .returns Errno.ENOMEM.result
    | .taskLimit => return .returns Errno.EAGAIN.result
    | .pidNamespaceMismatch => return .returns Errno.EINVAL.result
    | .started =>
      modifyKernel fun kernel => kernel.modifyKvmVm vcpu.vm fun vm =>
        { vm with nxRecoveryStarted := true }
  if vcpu.waitsForInit then return ← runAwaitingInit id vcpu signalled
  let old ← readRun vcpu
  let dirtyRegs := field old runDirtyRegsOffset runSyncFieldSize
  let invalidSyncFields :=
    field old runValidRegsOffset runSyncFieldSize > KVM_SYNC_X86_VALID_FIELDS ||
      dirtyRegs > KVM_SYNC_X86_VALID_FIELDS
  let wantsToRun := field old runImmediateExitOffset uint8Size == 0
  let sregsValid := SetSregs.registersValid ((old.drop runSregsOffset).take sregsSize)
  match ← Run.EntryChoice.read vm invalidSyncFields wantsToRun signalled sregsValid dirtyRegs with
  | .rejected image =>
    let old := if invalidSyncFields then old else withDirtyRegs old image
    writeRun vcpu (preserveStaleRunFields old image false)
    return .returns Errno.EINVAL.result
  | .completed stores signals completion =>
    writeRun vcpu (clearDirtyRegs old)
    applyGuestStores (← getCurrent) vm stores
    for signal in signals do applyIoeventfdSignal signal
    return .returns (← complete vcpu completion)
  | .entered stores =>
    let tid ← getCurrent
    writeRun vcpu (clearDirtyRegs old)
    applyGuestStores tid vm stores
    block (.driver (.kvmRun id))

def resume (tid : Tid) (task : Task) (entry : SyscallEntry) (id : KvmVcpuId) :
    SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let some vcpu := kernel.kvmVcpu? id
    | throw (.invariant "a task blocked in KVM_RUN names a vCPU the state does not hold")
  let some vm := kernel.kvmVm? vcpu.vm | throw .kvmVcpuVmMissing
  let finish (result : BitVec 64) : SysM (BitVec 64) := do
    modifyKernel fun kernel =>
      kernel.modifyTask tid fun task => { task with phase := .parked (entry.complete result) }
    return result
  if vcpu.waitsForInit then
    return ← finish (← wakeFromInitWait id vcpu
      (← Run.InitWake.read task.signalPending))
  match ← Run.ResumeChoice.read vm with
  | .store store =>
    applyGuestStore tid vm store.address store.bytes
    return 0
  | .signal writes =>
    applyIoeventfdSignal writes
    return 0
  | .complete completion =>
    if let .interrupted signal _ := completion then
      if !signal then throw (.input .invalid)
      if !task.signalPending then throw (.environment Run.unsignalledInterruption)
    if let some apicAccess := vm.apicAccessAddress then
      if vm.apicSlotCount == vm.memorySlotAddressSpaces then
        if (← Run.ApicAccessChoice.read) matches .removed then
          removeApicAccess vcpu.vm vm.space apicAccess
    finish (← complete vcpu completion)

private def executeVcpuRequest (id : KvmVcpuId) (vcpu : LinuxUser.Kvm.Vcpu)
    (vm : LinuxUser.Kvm.Vm) (request argument : BitVec 64) : SysM (BitVec 64) := do
  if request == KVM_GET_REGS then return ← opaqueVcpuGetter argument regsSize
  if request == KVM_GET_SREGS then return ← opaqueVcpuGetter argument sregsSize
  if request == KVM_GET_LAPIC then
    if !vm.hasIrqchip then return Errno.EINVAL.result
    return ← opaqueVcpuGetter argument lapicSize
  if request == KVM_SET_REGS then return ← opaqueSetter argument regsSize
  if request == KVM_SET_FPU then return ← opaqueSetter argument fpuSize
  if request == KVM_SET_SREGS then return ← setSregs id vcpu argument
  if request == KVM_SET_LAPIC then
    if !vm.hasIrqchip then return Errno.EINVAL.result
    return ← opaqueSetter argument lapicSize
  if request == KVM_SET_CPUID2 then return ← setCpuid argument
  if request == KVM_SET_MSRS then return ← setMsrs argument
  throw (.gap "unmodeled ioctl on a KVM vCPU descriptor")

def executeVcpu (id : KvmVcpuId) (request argument : BitVec 64) : SysM Outcome := do
  let task ← getCurrentTask
  let kernel := (← get).kernel
  let some object := kernel.kvmVcpu? id
    | throw .kvmVcpuMissing
  let some objectVm := kernel.kvmVm? object.vm
    | throw .kvmVcpuVmMissing
  if task.space != objectVm.space then return .returns Errno.EIO.result
  if kernel.kvmVcpuRunning id then
    throw (.gap "a vCPU ioctl while another task runs that vCPU")
  if request == KVM_RUN then
    if argument != 0 then return .returns Errno.EINVAL.result
    return ← runVcpu id object objectVm
  return .returns (← executeVcpuRequest id object objectVm request argument)

end LinuxUser.Kvm
