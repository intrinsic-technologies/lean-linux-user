import LinuxUser.Syscalls.Seccomp
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Prctl

def number : BitVec 64 := 157

structure Arguments where
  option : BitVec 32
  arg2 : BitVec 64
  arg3 : BitVec 64
  arg4 : BitVec 64
  arg5 : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.truncate 32, raw.arg2, raw.arg3, raw.arg4, raw.arg5⟩

namespace Arguments

@[match_pattern] def PR_SET_NAME : Nat := 15
@[match_pattern] def PR_GET_NAME : Nat := 16
@[match_pattern] def PR_GET_SECCOMP : Nat := 21
@[match_pattern] def PR_SET_SECCOMP : Nat := 22
@[match_pattern] def PR_SET_NO_NEW_PRIVS : Nat := 38
@[match_pattern] def PR_GET_NO_NEW_PRIVS : Nat := 39
@[match_pattern] def PR_GET_TID_ADDRESS : Nat := 40

end Arguments

def nameBytes (name : List UInt8) : List UInt8 :=
  let payload := (name.takeWhile (· != 0)).take 15
  payload ++ List.replicate (16 - payload.length) 0

private def readName (space : AddressSpace) (backing : BackingStore) :
    Nat → Nat → Option (List UInt8)
  | _, 0 => some []
  | address, remaining + 1 => do
    guard (AddressSpace.isUserRange address 1)
    let [byte] ← space.readBytes backing address 1 | none
    if byte == 0 then return []
    return byte :: (← readName space backing (address + 1) remaining)

inductive TidAddressChoice where
  | supported
  | compiledOut
  deriving DecidableEq

def TidAddressChoice.toAnswers : TidAddressChoice → List Answer
  | .supported => [.ok]
  | .compiledOut => [.error Errno.EINVAL]

def TidAddressChoice.read : SysM TidAddressChoice := do
  return if ← readSucceedsOr Errno.EINVAL then .supported else .compiledOut

private def setName (address : BitVec 64) : SysM (BitVec 64) := do
  checkUserString address.toNat 15
  let name? := readName (← getAddressSpace) (← get).kernel.backing address.toNat 15
  let some name := name? | return Errno.EFAULT.result
  if !(← readSucceedsOr Errno.EFAULT) then return Errno.EFAULT.result
  modifyCurrentTask fun task => { task with name }
  return 0

def execute (args : Arguments) : SysM (BitVec 64) := do
  match args.option.toNat with
  | Arguments.PR_SET_NAME => setName args.arg2
  | Arguments.PR_GET_NAME =>
    let bytes := nameBytes (← getCurrentTask).name
    return if ← writeUserBytes args.arg2 bytes then 0 else Errno.EFAULT.result
  | Arguments.PR_GET_TID_ADDRESS =>
    if let .compiledOut ← TidAddressChoice.read then return Errno.EINVAL.result
    let address := (← getCurrentTask).clearChildTid
    return if ← writeUser64 args.arg2 address then 0 else Errno.EFAULT.result
  | Arguments.PR_SET_NO_NEW_PRIVS =>
    if args.arg2 != 1 || args.arg3 != 0 || args.arg4 != 0 || args.arg5 != 0 then
      return Errno.EINVAL.result
    modifyCurrentTask fun task => { task with noNewPrivs := true }
    return 0
  | Arguments.PR_GET_NO_NEW_PRIVS =>
    if args.arg2 != 0 || args.arg3 != 0 || args.arg4 != 0 || args.arg5 != 0 then
      return Errno.EINVAL.result
    return if (← getCurrentTask).noNewPrivs then 1 else 0
  | Arguments.PR_GET_SECCOMP =>
    return if (← getCurrentTask).seccompFilters.isEmpty then 0
      else BitVec.ofNat 64 Seccomp.SECCOMP_MODE_FILTER
  | Arguments.PR_SET_SECCOMP =>
    if args.arg2 == BitVec.ofNat 64 Seccomp.SECCOMP_MODE_STRICT then Seccomp.setModeStrict
    else if args.arg2 == BitVec.ofNat 64 Seccomp.SECCOMP_MODE_FILTER then
      Seccomp.setModeFilter 0 args.arg3
    else return Errno.EINVAL.result
  | _ => throw (.gap "prctl option")

end LinuxUser.Syscalls.Prctl
