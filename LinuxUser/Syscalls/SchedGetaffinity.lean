import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.SchedGetaffinity

def number : BitVec 64 := 204

structure Arguments where
  pid : BitVec 32
  len : BitVec 32
  mask : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32, raw.arg3⟩

def bitsPerByte : Nat := 8

def maxProcessors : Nat := 8192

def fixedMaskSize : Nat := 4 * wordSize

def Arguments.bits (arguments : Arguments) : Nat := (arguments.len * BitVec.ofNat 32 bitsPerByte).toNat

def Arguments.maskBound (arguments : Arguments) : Nat :=
  min arguments.len.toNat (min (maxProcessors / bitsPerByte)
    (max fixedMaskSize (arguments.bits / bitsPerByte)))

inductive Choice (arguments : Arguments) where
  | prepared
  | failed (error : Errno)
    (allowed : (error = Errno.EINVAL ∧ arguments.bits < maxProcessors) ∨ error = Errno.ENOMEM)
  deriving DecidableEq

def Choice.toAnswers {arguments : Arguments} : Choice arguments → List Answer
  | .prepared => [.value 0]
  | .failed error _ => [.error error]

def Choice.read (arguments : Arguments) : SysM (Choice arguments) := do
  match ← readAnswer with
  | .error error =>
    if allowed : (error = Errno.EINVAL ∧ arguments.bits < maxProcessors) ∨ error = Errno.ENOMEM then
      return .failed error allowed
    else throw (.input .invalid)
  | .value 0 => return .prepared
  | _ => throw (.input .invalid)

inductive MaskChoice (arguments : Arguments) where
  | denied (error : Errno) (allowed : error = Errno.EACCES ∨ error = Errno.EPERM)
  | returned (mask : List UInt8)
    (valid : mask.isEmpty = false ∧ mask.length % wordSize = 0 ∧ mask.length ≤ arguments.maskBound)
  deriving DecidableEq

def MaskChoice.toAnswers {arguments : Arguments} : MaskChoice arguments → List Answer
  | .denied error _ => [.error error]
  | .returned mask _ => [.bytes mask]

def MaskChoice.read (arguments : Arguments) : SysM (MaskChoice arguments) := do
  match ← readAnswer with
  | .error error =>
    if allowed : error = Errno.EACCES ∨ error = Errno.EPERM then return .denied error allowed
    else throw (.input .invalid)
  | .bytes mask =>
    if valid : mask.isEmpty = false ∧ mask.length % wordSize = 0 ∧
        mask.length ≤ arguments.maskBound then
      return .returned mask valid
    throw (.input .invalid)
  | _ => throw (.input .invalid)

def maskAnswers (mask : List UInt8) (copied : Nat) : List Answer :=
  [.value 0, .bytes mask, .value copied]

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.len.toNat % wordSize != 0 || arguments.bits == 0 then return Errno.EINVAL.result
  if let .failed error _ ← Choice.read arguments then return error.result
  if arguments.pid.toInt < 0 then return Errno.ESRCH.result
  if arguments.pid != 0 then
    let caller ← getCurrentTask
    let some target := (← get).kernel.task? ⟨arguments.pid.toNat⟩
      | throw (.gap "sched_getaffinity unrepresented target")
    if target.process != caller.process then throw (.gap "sched_getaffinity another process")
  match ← MaskChoice.read arguments with
  | .denied error _ => return error.result
  | .returned mask _ =>
    if ← writeUserBytes arguments.mask mask (checkFullRange := true) then
      return BitVec.ofNat 64 mask.length
    else return Errno.EFAULT.result

end LinuxUser.Syscalls.SchedGetaffinity
