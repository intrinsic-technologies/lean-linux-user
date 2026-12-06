import LinuxUser.Machine.Platform
import X86.UserProcess.Profile

namespace LinuxUser.Machine.Profile

open X86 X86.Machine X86.UserProcess

open X86.Machine.Cpuid (featureInformationLeaf cacheDescriptorLeaf structuredFeatureLeaf
  processorTraceLeaf extendedFeatureInformationLeaf addressSizeLeaf unsupportedLeafAnswer)

def cpuidConfig : Cpuid.Config := {
  maxBasic := 0x14
  maxExtended := 0x80000008
  vendor := (0x756e6547, 0x6c65746e, 0x49656e69)
  entries := #[
    ⟨featureInformationLeaf, 0, (0, 0x800, 0, 0x07899171)⟩,
    ⟨cacheDescriptorLeaf, 0, (1, 0, 0, 0)⟩,
    ⟨structuredFeatureLeaf, 0, (2, 0, 0, 0)⟩, ⟨structuredFeatureLeaf, 1, (0, 0, 0, 0)⟩,
    ⟨structuredFeatureLeaf, 2, (0, 0, 0, 0)⟩,
    ⟨processorTraceLeaf, 0, (0, 0, 0, 0)⟩,
    ⟨extendedFeatureInformationLeaf, 0, (0, 0, 0, 0x24100800)⟩,
    ⟨addressSizeLeaf, 0, (0x3034, 0, 0, 0)⟩]
  unlistedAnswer := some unsupportedLeafAnswer
  subleafIndependentLeaves :=
    [featureInformationLeaf, cacheDescriptorLeaf, extendedFeatureInformationLeaf, addressSizeLeaf] }

def cpuid : Cpuid.Query := cpuidConfig.toQuery

def processorSeed : X86.State Unit :=
  Profile.initialState .user (fun _ => false) () (Vector.replicate 16 0) 0 default 0x1000 0

@[instance_reducible]
def processor : Processor :=
  (Processor.initialize cpuid processorSeed .Core).toOption.get (by
    unfold Processor.initialize Processor.readGeometry
    with_unfolding_all rfl)

@[instance_reducible]
def fxsaveReservedSlot : Bindings.Fxsave.ReservedSlot := { padding := some 0 }

@[instance_reducible]
def fxsaveBindings {σ : Type} : Bindings.Fxsave σ where
  optionalFields := ⟨fun _ _ => pure (Bindings.Fxsave.OptionalFields.encode
    { mxcsr := true, xmm := true })⟩
  alignment := ⟨fun _ _ => throw (.externalFailure "unsupported FXSAVE alignment-check choice")⟩
  pageFaultPriority := ⟨fun _ _ _ =>
    throw (.externalFailure "unsupported FXSAVE fault-priority choice")⟩
  reservedHeader := ⟨fun _ _ => pure (Bindings.Fxsave.ReservedHeader.encode
    { ftwReservedByte := some 0, fopHigh := 0, fcsHigh := some 0, fdsHigh := some 0 })⟩
  reservedSlot := ⟨fun _ _ _ => pure fxsaveReservedSlot.encode⟩
  scheduleDomain := ⟨fun _ _ => pure false⟩
  writeSwap := ⟨fun _ _ _ _ => pure false⟩

@[instance_reducible]
def hardwareBindings : Bindings := {
  numerical := {
    reciprocal := ⟨fun _ => throw (.externalFailure "unused numerical callback")⟩
    reciprocalSqrt := ⟨fun _ => throw (.externalFailure "unused numerical callback")⟩
    exp2m1 := ⟨fun _ => throw (.externalFailure "unused numerical callback")⟩
    sin := ⟨fun _ => throw (.externalFailure "unused numerical callback")⟩
    cos := ⟨fun _ => throw (.externalFailure "unused numerical callback")⟩
    sincos := ⟨fun _ => throw (.externalFailure "unused numerical callback")⟩
    tan := ⟨fun _ => throw (.externalFailure "unused numerical callback")⟩
    atan2 := ⟨fun _ _ => throw (.externalFailure "unused numerical callback")⟩
    mulLog2 := ⟨fun _ _ => throw (.externalFailure "unused numerical callback")⟩
    mulLog2p1 := ⟨fun _ _ => throw (.externalFailure "unused numerical callback")⟩ }
  remainderReduction := { reduction := ⟨fun _ _ _ => throw (.externalFailure "unused remainder callback")⟩ }
  fxsave := fxsaveBindings
  compareMemory := {
    order := ⟨fun _ _ _ _ _ => throw (.externalFailure "unused compare callback")⟩
    fault := ⟨fun _ _ => throw (.externalFailure "unused compare callback")⟩
    probe := ⟨fun _ _ _ _ => throw (.externalFailure "unused compare callback")⟩ }
  stackReturn := {
    swap := ⟨fun _ _ _ _ => throw (.externalFailure "unused return callback")⟩
    validation := ⟨fun _ _ _ _ _ => throw (.externalFailure "unused return callback")⟩ }
  memoryType := { MemoryType.Config.default with mtrrCap := 0 }
  cacheControl := Bindings.CacheControl.unavailable
  msrReadAllowedFallback := inferInstance
  msrWriteAllowedFallback := inferInstance
  msrReadFallback := inferInstance
  msrWriteBehaviorFallback := inferInstance
  msrCommitFallback := inferInstance
  portRead := inferInstance
  portWrite := inferInstance
  invalidateAllTranslations := ⟨pure ()⟩
  invalidateTranslations := inferInstance
  cacheInvalidate := inferInstance
  cacheFlush := inferInstance
  cacheWriteback := inferInstance
  prefetch := Bindings.Cache.ignorePrefetch
  stringStride := ⟨fun _ count => pure (min 1 count)⟩
  timestamp := inferInstance
  processor := processor
  daz16 := ⟨fun _ => throw (.externalFailure "unused DAZ16 callback")⟩
  ftz16 := ⟨fun _ => throw (.externalFailure "unused FTZ16 callback")⟩ }

def platform : Machine.Platform := { bindings := hardwareBindings }

def platformWithVendor (vendor : BitVec 32 × BitVec 32 × BitVec 32) :
    Except String Machine.Platform :=
  match Processor.initialize { cpuidConfig with vendor }.toQuery processorSeed .Core with
  | .ok processor => .ok { platform with bindings := { hardwareBindings with processor } }
  | .error (.externalFailure why) => .error s!"the CPUID answers do not give a valid processor: {why}"
  | .error _ => .error "the CPUID answers do not give a valid processor"

def validSegment (segment : X86.Helpers.Segment) (code stack usesBase : Bool) : Bool :=
  (segment.descriptor.read : Except (X86.Runtime.Error Empty) (BitVec 64)).isOk &&
  (segment.descriptor_high.read : Except (X86.Runtime.Error Empty) (BitVec 64)).isOk &&
  segment.descriptor_valid.isSome && segment.is_code == some code &&
  segment.is_stack == some stack && segment.is_64bit_mode_data_segment == some usesBase

def validSegments (context : ThreadContext) : Bool :=
  let cs := context.CS
  let ss := context.SS
  validSegment cs true false false && validSegment ss false true false &&
  ([context.DS, context.ES].all fun segment => validSegment segment false false false) &&
  ([context.FS, context.GS].all fun segment => validSegment segment false false true) &&
  cs.descriptor_valid == some true && ss.descriptor_valid == some true &&
  cs.selector &&& 0xfffc != 0 && ss.selector &&& 0xfffc != 0 &&
  X86.Helpers.Segment_Selector.RPL cs.selector == 3 &&
  X86.Helpers.Segment_Selector.RPL ss.selector == 3 &&
  ((cs.descriptor.read : Except (X86.Runtime.Error Empty) (BitVec 64)).toOption.any fun descriptor =>
    X86.Helpers.Segment_Descriptor.S descriptor == 1 &&
    X86.Helpers.Segment_Descriptor.Code descriptor == 1 &&
    X86.Helpers.Segment_Descriptor.P descriptor == 1 &&
    X86.Helpers.Segment_Descriptor.DPL descriptor == 3 &&
    X86.Helpers.Segment_Descriptor.L descriptor == 1 &&
    X86.Helpers.Segment_Descriptor.D descriptor == 0) &&
  ((ss.descriptor.read : Except (X86.Runtime.Error Empty) (BitVec 64)).toOption.any fun descriptor =>
    X86.Helpers.Segment_Descriptor.S descriptor == 1 &&
    X86.Helpers.Segment_Descriptor.Code descriptor == 0 &&
    X86.Helpers.Segment_Descriptor.P descriptor == 1 &&
    X86.Helpers.Segment_Descriptor.DPL descriptor == 3 &&
    X86.Helpers.Segment_Descriptor.W descriptor == 1)

end LinuxUser.Machine.Profile
