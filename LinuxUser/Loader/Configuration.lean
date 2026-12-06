import LinuxUser.Time
import LinuxUser.Kvm

namespace LinuxUser.Loader

structure LogicalCpu where
  id : BitVec 32 := 0
  node : BitVec 32 := 0

structure Host where
  vdso : Bool := false
  compatBrk : Bool := false
  legacyLayout : Bool := false
  personality : Nat := 0
  binfmtMisc : Bool := false
  mappable : Bool := true
  overcommit : Nat := 1
  memory : Option Nat := none
  maxMapCount : Nat := 65530
  pku : Bool := false
  rseq : Bool := true
  processor : LogicalCpu := {}
  timezone : Timezone := {}
  lsmMmapMinAddr : Option Nat := none
  kvm : Kvm.HostConfig
  nsmMinor : Option Nat := none
  bpfJitEnable : Nat
  bpfJitHarden : Nat

structure Configuration where
  dacMmapMinAddr : Nat
  stackGuardGap : Nat
  hwcap : Nat
  hwcap2 : Nat
  minSigStackSize : Nat
  rseqFeatureSize : Nat
  rseqAlign : Nat
  host : Host

end LinuxUser.Loader
