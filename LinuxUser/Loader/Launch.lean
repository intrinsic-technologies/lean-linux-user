import LinuxUser.Loader.Executable
import LinuxUser.Process
import LinuxUser.FileTable
import LinuxUser.FileSystem.FsContext
import LinuxUser.Credentials
import LinuxUser.SchedulingAttributes
import LinuxUser.Loader.Configuration

namespace LinuxUser.Loader

structure Input where
  argv : List (List UInt8)
  envp : List (List UInt8)
  execfn : List UInt8

structure Inherited where
  descriptors : FileTable := .empty
  openFiles : OpenFileTable := .empty
  ttys : Std.TreeMap TtyId Tty compare := {}
  pipes : Std.TreeMap PipeId Pipe compare := {}
  fileSystem : FileSystem := .empty
  backing : BackingStore := {}
  fsContext : FsContext := .empty
  callerCredentials : Option Credentials := none
  limits : ResourceLimits := {}
  parentTgid : Option (BitVec 32) := none
  childSubreaper : Recorded Bool := .unknown
  supplementaryGroups : List GroupId := []
  capabilities : Capabilities := {}
  permittedCapabilities : Option Capabilities := none
  noSetuidFixup : Bool := false
  ambientCapabilities : Capabilities := .empty
  inheritableCapabilities : Capabilities := .empty
  boundingCapabilities : Capabilities := .full
  uidMap : Recorded IdMap := .unknown
  gidMap : Recorded IdMap := .unknown
  overflowIds : Recorded (UserId × GroupId) := .unknown
  descriptorCeiling : Recorded (BitVec 64) := .unknown
  fileIdentitiesMapped : Bool := true
  nestedPidNamespace : Recorded Bool := .unknown
  blockedSignals : BitVec 64 := 0
  ignoredSignals : BitVec 64 := 0
  unkillableCleared : Bool := false
  signalStackFlags : BitVec 32 := 0
  signalFault : Signal.FaultRecord := {}
  schedAttrs : SchedulingAttributes := {}
  noNewPrivs : Bool := false
  mdwe : Bool := false
  tscDisabled : Bool := false
  ioPorts : Bool := false

structure Launch extends Configuration where
  uid : UserId
  euid : UserId
  gid : GroupId
  egid : GroupId
  secure : Bool
  rawio : Bool := false
  inherited : Inherited := {}

def Launch.credentials (launch : Launch) : Credentials :=
  let effective : Capabilities := launch.inherited.capabilities.set Capability.sysRawio launch.rawio
  { uid := launch.uid, euid := launch.euid, gid := launch.gid, egid := launch.egid
    fsuid := launch.euid, fsgid := launch.egid, sgid := some launch.egid
    supplementaryGroups := launch.inherited.supplementaryGroups
    capabilities := effective
    permittedCapabilities := launch.inherited.permittedCapabilities.getD effective
    ambientCapabilities := launch.inherited.ambientCapabilities
    inheritableCapabilities := launch.inherited.inheritableCapabilities
    boundingCapabilities := launch.inherited.boundingCapabilities
    noSetuidFixup := launch.inherited.noSetuidFixup }

def Launch.stackLimit? (launch : Launch) : Option Nat :=
  ((launch.inherited.limits.limit RLIMIT_STACK).map (·.soft.toNat)).toOption

def Launch.stackLimit (launch : Launch) : Nat := launch.stackLimit?.getD 0

def Launch.execStackLimit (launch : Launch) : Nat :=
  if launch.secure then min launch.stackLimit stackLimitDefault else launch.stackLimit

def Launch.keptStackLimit (launch : Launch) : Recorded ResourceLimit :=
  (launch.inherited.limits.limit RLIMIT_STACK).map fun limit =>
    { limit with soft := BitVec.ofNat 64 launch.execStackLimit }

def Launch.keptLimits (launch : Launch) : ResourceLimits :=
  match launch.keptStackLimit.toOption with
  | some limit => launch.inherited.limits.insert RLIMIT_STACK limit
  | none => launch.inherited.limits

def Launch.limit? (launch : Launch) (resource : Nat) : Option Nat :=
  ((launch.inherited.limits.limit resource).map (·.soft.toNat)).toOption

structure Choice where
  stackTop : Nat
  stackAlign : Nat
  randomizeBrk : Bool
  brkOffset : Nat
  random : List UInt8
  loadBias : Nat := 0
  interpreterBias : Option Nat := none

def mmapRandomBitsMax : Nat := 32

def mmapRandomMax : Nat := (2 ^ mmapRandomBitsMax - 1) * pageSize

def Executable.firstVaddr (executable : Executable) : Nat :=
  (executable.loads.head?.map (·.vaddr)).getD 0

def Executable.interpretedPieBase? (executable : Executable) (bias : Nat) : Option Nat :=
  let low := add64 bias executable.firstVaddr
  let alignment := executable.maximumAlignment
  let (base, first, last) :=
    if alignment = 0 then
      (add64 low ((elfEtDynBase % pageSize + pageSize - low % pageSize) % pageSize), elfEtDynBase,
        elfEtDynBase + mmapRandomMax)
    else
      ((low + alignment - 1) / alignment * alignment % wordModulus, elfEtDynBase / alignment * alignment,
        (elfEtDynBase + mmapRandomMax) / alignment * alignment)
  if bias % pageSize = 0 ∧ bias < wordModulus ∧ (base + wordModulus - low) % wordModulus < pageSize ∧
      first ≤ base ∧ base ≤ last then
    some base
  else none

def Choice.LoadBiasAllowed (c : Choice) (e : Executable) : Prop :=
  if !e.isPie then c.loadBias = 0
  else if e.isStaticPie then
    c.loadBias % e.alignment = 0 ∧
      (e.mappingSize ≤ taskSize → c.loadBias + e.mappingSize ≤ taskSize)
  else (e.interpretedPieBase? c.loadBias).isSome

instance (c : Choice) (e : Executable) : Decidable (c.LoadBiasAllowed e) := by
  unfold Choice.LoadBiasAllowed
  split
  · infer_instance
  · split <;> infer_instance

structure Choice.Possible (choice : Choice) (executable : Executable) : Prop where
  stackAligned : choice.stackTop % pageSize = 0
  stackBelow : choice.stackTop ≤ taskSize
  stackRange : taskSize - choice.stackTop ≤ (stackRandomPages + 2) * pageSize
  align : choice.stackAlign < 8192
  brkAligned : choice.brkOffset % pageSize = 0
  brkRange : choice.brkOffset < 0x40000000
  brkFixed : choice.randomizeBrk = false → choice.brkOffset = 0
  random : choice.random.length = 16
  loadBiasAllowed : choice.LoadBiasAllowed executable
  interpreterPresent : choice.interpreterBias.isSome = executable.interpreterHeader.isSome
  interpreterAligned : choice.interpreterBias.getD 0 % pageSize = 0

instance (c : Choice) (e : Executable) : Decidable (c.Possible e) :=
  decidable_of_iff
    (c.stackTop % pageSize = 0 ∧ c.stackTop ≤ taskSize ∧
      taskSize - c.stackTop ≤ (stackRandomPages + 2) * pageSize ∧ c.stackAlign < 8192 ∧
      c.brkOffset % pageSize = 0 ∧ c.brkOffset < 0x40000000 ∧
      (c.randomizeBrk = false → c.brkOffset = 0) ∧ c.random.length = 16 ∧
      c.LoadBiasAllowed e ∧ c.interpreterBias.isSome = e.interpreterHeader.isSome ∧
      c.interpreterBias.getD 0 % pageSize = 0)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩,
     fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩

def bias (executable : Executable) (choice : Choice) : Nat :=
  if executable.isPie then choice.loadBias else 0

def entryPoint (executable : Executable) (choice : Choice)
    (interpreter : Option Interpreter) : Nat :=
  interpreter.elim (add64 executable.entry (bias executable choice))
    fun interpreter => add64 interpreter.elf.entry (choice.interpreterBias.getD 0)

end LinuxUser.Loader
