import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Getrandom

def number : BitVec 64 := 318

structure Arguments where
  address : BitVec 64
  length : BitVec 64
  flags : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1, raw.arg2, raw.arg3.setWidth 32⟩

def GRND_NONBLOCK : BitVec 32 := 1
def GRND_RANDOM : BitVec 32 := 2
def GRND_INSECURE : BitVec 32 := 4

def Arguments.has (arguments : Arguments) (flag : BitVec 32) : Bool :=
  arguments.flags &&& flag != 0

def Arguments.count (arguments : Arguments) : Nat := min arguments.length.toNat 0x7ffff000

def waitFails (randomReady : Bool) (arguments : Arguments) (error : Errno) : Bool :=
  !randomReady &&
    !arguments.has GRND_INSECURE &&
    ((error == Errno.EAGAIN && arguments.has GRND_NONBLOCK) ||
     (error == Errno.EINTR && !arguments.has GRND_NONBLOCK))

inductive Choice (randomReady : Bool) (arguments : Arguments) where
  | failed (error : Errno) (allowed : waitFails randomReady arguments error = true)
  | copies (count : Nat) (within : count ≤ arguments.count)
  deriving DecidableEq

def Choice.toAnswers {randomReady : Bool} {arguments : Arguments} :
    Choice randomReady arguments → List Answer
  | .failed error _ => [.error error]
  | .copies count _ => [.value count]

def Choice.read (randomReady : Bool) (arguments : Arguments) :
    SysM (Choice randomReady arguments) := do
  match ← readAnswer with
  | .error error =>
    if allowed : waitFails randomReady arguments error = true then return .failed error allowed
    else throw (.input .invalid)
  | .value count =>
    if within : count ≤ arguments.count then return .copies count within
    throw (.input .invalid)
  | _ => throw (.input .invalid)

def byteAnswers (bytes : List UInt8) : List Answer :=
  .value bytes.length :: bytes.map (fun byte => .value byte.toNat)

private def readBytes (count : Nat) : SysM (List UInt8) := do
  let items ← readAnswers count
  let bytes ← items.mapM fun answer => do
    let .value value := answer | throw (.input .invalid)
    if value ≥ 256 then throw (.input .invalid)
    pure (UInt8.ofNat value)
  return bytes

def complete (kernel : KernelData) (arguments : Arguments) (bytes : List UInt8) :
    Option Effect := do
  let requested := arguments.count
  guard (bytes.length ≤ requested)
  let kernel := if !arguments.has GRND_INSECURE then { kernel with randomReady := true } else kernel
  if !AddressSpace.isUserRange arguments.address.toNat requested then
    guard bytes.isEmpty
    return .returning Errno.EFAULT.result kernel
  let kernel ← kernel.copyToUser arguments.address.toNat bytes
  return .returning (if requested != 0 && bytes.isEmpty then Errno.EFAULT.result
    else BitVec.ofNat 64 bytes.length) kernel

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.has (~~~(GRND_NONBLOCK ||| GRND_RANDOM ||| GRND_INSECURE)) ||
      (arguments.has GRND_RANDOM && arguments.has GRND_INSECURE) then
    return Errno.EINVAL.result
  let kernel := (← get).kernel
  match ← Choice.read kernel.randomReady arguments with
  | .failed error _ => return error.result
  | .copies count _ =>
    if AddressSpace.isUserRange arguments.address.toNat arguments.count then
      checkUserAccess .write arguments.address.toNat arguments.count
    let bytes ← readBytes count
    let space ← getAddressSpace
    if count == 0 && AddressSpace.isUserRange arguments.address.toNat arguments.count then
      checkShortCopyFault 0
        (space.accessiblePrefix kernel.backing .write arguments.address.toNat arguments.count)
    let some result := complete kernel arguments bytes | throw (.input .invalid)
    applyEffect result

end LinuxUser.Syscalls.Getrandom
