import LinuxUser.Syscalls.Prlimit64

namespace LinuxUser.Syscalls.Getrlimit

def number : BitVec 64 := 97

structure Arguments where
  resource : BitVec 32
  rlim : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2⟩

structure Choice where
  count : Nat

def Choice.toAnswers (choice : Choice) : List Answer := [.value choice.count]

private def Choice.read : SysM Choice := do
  let .value count ← readAnswer | throw (.input .invalid)
  if count ≤ Prlimit64.pairSize then return ⟨count⟩ else throw (.input .invalid)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let resource := arguments.resource.toNat
  if resource ≥ RLIM_NLIMITS then return Errno.EINVAL.result
  let limit ← ((← getProcess).limits.limit resource).require .getrlimitLimitPair
  let choice ← Choice.read
  Prlimit64.storePair (← get).kernel arguments.rlim limit choice.count

end LinuxUser.Syscalls.Getrlimit
