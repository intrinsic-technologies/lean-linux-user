import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Prlimit64

def number : BitVec 64 := 302

structure Arguments where
  pid : BitVec 32
  resource : BitVec 32
  newLimit : BitVec 64
  oldLimit : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32, raw.arg3, raw.arg4⟩

def pairSize : Nat := 16

def encode (limit : ResourceLimit) : List UInt8 :=
  littleEndianBytes limit.soft.toNat 8 ++ littleEndianBytes limit.hard.toNat 8

def decode (bytes : List UInt8) : ResourceLimit :=
  ⟨BitVec.ofNat 64 (littleEndianAt bytes 0 8), BitVec.ofNat 64 (littleEndianAt bytes 8 8)⟩

def storePair (kernel : KernelData) (address : BitVec 64) (pair : ResourceLimit) (count : Nat) :
    SysM (BitVec 64) := do
  setKernel kernel
  if count == 0 && !AddressSpace.isUserRange address.toNat pairSize then return Errno.EFAULT.result
  return if ← writeUserBytesWithCount address (encode pair) count then 0 else Errno.EFAULT.result

inductive Target where
  | caller
  | otherThread
  | outsideModel

def Target.of (kernel : KernelData) (arguments : Arguments) (caller : Tid)
    (process : ProcessId) : Target :=
  if arguments.pid == 0 || arguments.pid.toNat == caller.val then .caller
  else if (kernel.task? ⟨arguments.pid.toNat⟩).any (·.process == process) then .otherThread
  else .outsideModel

def failureErrnos : Target → List Errno
  | .caller | .outsideModel => []
  | .otherThread => [Errno.EPERM]

def mayFailWith (arguments : Arguments) (target : Target) (newRead : Bool) (error : Errno) :
    Bool :=
  (arguments.newLimit != 0 && error == Errno.EFAULT) || !newRead || arguments.pid.toInt < 0 ||
    target matches .outsideModel || (failureErrnos target).contains error

inductive Choice (arguments : Arguments) (target : Target) (newRead : Bool) where
  | denied (error : Errno) (allowed : mayFailWith arguments target newRead error = true)
  | copy (count : Nat) (within : count ≤ pairSize)
  deriving DecidableEq

def Choice.toAnswers {arguments : Arguments} {target : Target} {newRead : Bool} :
    Choice arguments target newRead → List Answer
  | .denied error _ => [.error error]
  | .copy count _ => [.value count]

def Choice.read (arguments : Arguments) (target : Target) (newRead : Bool) :
    SysM (Choice arguments target newRead) := do
  match ← readAnswer with
  | .error error =>
    if allowed : mayFailWith arguments target newRead error = true then
      return .denied error allowed
    else throw (.input .invalid)
  | .value count =>
    if within : count ≤ pairSize then return .copy count within else throw (.input .invalid)
  | _ => throw (.input .invalid)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.newLimit != 0 then checkUserAccess .read arguments.newLimit.toNat pairSize
  let kernel := (← get).kernel
  let caller ← getCurrentTask
  let space ← getAddressSpace
  let newLimit := if arguments.newLimit == 0 then some none
    else if AddressSpace.isUserRange arguments.newLimit.toNat pairSize then
      (space.readBytes kernel.backing arguments.newLimit.toNat pairSize).map (some ∘ decode)
    else none
  let choice ← Choice.read arguments
    (Target.of kernel arguments (← getCurrent) caller.process) newLimit.isSome
  if let .denied error _ := choice then
    if arguments.newLimit != 0 && error == Errno.EFAULT then return error.result
  let some newLimit := newLimit | return Errno.EFAULT.result
  if arguments.pid.toInt < 0 then return Errno.ESRCH.result
  if arguments.pid != 0 then
    let some target := kernel.task? ⟨arguments.pid.toNat⟩ | throw .unsupported
    if target.process != caller.process then throw .unsupported
  match choice with
  | .denied error _ => return error.result
  | .copy count _ =>
    let resource := arguments.resource.toNat
    if resource ≥ RLIM_NLIMITS then return Errno.EINVAL.result
    if let some limit := newLimit then
      if limit.soft > limit.hard then return Errno.EINVAL.result
      if resource == RLIMIT_NOFILE then
        let ceiling ← kernel.hostFacts.descriptorCeiling.require .prlimit64NofileCeiling
        if limit.hard > ceiling then return Errno.EPERM.result
    if newLimit.isNone && arguments.oldLimit == 0 then
      if count != 0 then throw (.input .invalid)
      return 0
    let process ← getProcess
    let oldLimit ← (process.limits.limit resource).require .getrlimitLimitPair
    if let some limit := newLimit then
      if limit.hard > oldLimit.hard && !caller.credentials.capabilities.sysResource then
        return Errno.EPERM.result
    if arguments.oldLimit == 0 && count != 0 then throw (.input .invalid)
    if resource == RLIMIT_CPU && newLimit.any (·.soft != RLIM_INFINITY) then
      throw (.gap cpuLimitGap)
    let changed := match newLimit with
      | none => kernel
      | some limit => kernel.modifyProcess caller.process fun process =>
          { process with limits := process.limits.insert resource limit }
    if arguments.oldLimit == 0 then return ← applyEffect (.returning 0 changed)
    storePair changed arguments.oldLimit oldLimit count

end LinuxUser.Syscalls.Prlimit64
