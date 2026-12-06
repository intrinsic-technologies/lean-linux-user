import LinuxUser.Syscalls.Monad
import LinuxUser.Syscalls.Memory.Range

namespace LinuxUser.Syscalls

def wordSize : Nat := 8

def readUserBytes (address : BitVec 64) (count : Nat) : SysM (Option (List UInt8)) := do
  checkUserAccess .read address.toNat count
  if count == 0 then return some []
  let backing := (← get).kernel.backing
  let space ← getAddressSpace
  let some bytes := if AddressSpace.isUserRange address.toNat count then
      space.readBytes backing address.toNat count else none
    | return none
  if !(← readSucceedsOr Errno.EFAULT) then return none
  return some bytes

def readUser32 (address : BitVec 64) : SysM (Option (BitVec 32)) := do
  return (← readUserBytes address 4).map fun bytes => BitVec.ofNat 32 (littleEndian bytes)

def readUser64 (address : BitVec 64) : SysM (Option (BitVec 64)) := do
  return (← readUserBytes address 8).map fun bytes => BitVec.ofNat 64 (littleEndian bytes)

def readUserTimeSpec (address : BitVec 64) : SysM (Option TimeSpec) := do
  return (← readUserBytes address 16).map fun bytes =>
    ⟨BitVec.ofNat 64 (littleEndianAt bytes 0 8), littleEndianAt bytes 8 8⟩

private def writeUserScalar (count : Nat) (address : BitVec 64)
    (value : BitVec (8 * count)) : SysM Bool := do
  checkUserAccess .write address.toNat count
  let kernel := (← get).kernel
  let stored := if AddressSpace.isUserRange address.toNat count then
      kernel.copyToUser address.toNat (littleEndianBytes value.toNat count) else none
  let some kernel := stored | do failStore address count; return false
  if !(← readSucceedsOr Errno.EFAULT) then
    failStore address count
    return false
  setKernel kernel
  return true

def writeUser64 (address value : BitVec 64) : SysM Bool :=
  writeUserScalar 8 address value

def writeUser32 (address : BitVec 64) (value : BitVec 32) : SysM Bool :=
  writeUserScalar 4 address value

def checkShortCopyFault (count reachable : Nat) : SysM Unit := do
  if count < reachable then
    let .error error ← readAnswer | throw (.input .invalid)
    if error != Errno.EFAULT then throw (.input .invalid)

inductive CopyEnd where
  | completed
  | memoryFault
  | environmentFault
  deriving DecidableEq

def writeUserBytesEnd (address : BitVec 64) (bytes : List UInt8)
    (count : Nat) (checkFullRange : Bool := false) : SysM CopyEnd := do
  if address.toNat ≤ Memory.Range.taskSize &&
      (!checkFullRange || AddressSpace.isUserRange address.toNat bytes.length) then
    checkUserAccess .write address.toNat (min bytes.length (Memory.Range.taskSize - address.toNat))
  let kernel := (← get).kernel
  let space ← getAddressSpace
  if address.toNat > Memory.Range.taskSize ||
      (checkFullRange && !AddressSpace.isUserRange address.toNat bytes.length) then
    if count != 0 then throw (.input .invalid)
    return .memoryFault
  let bounded := min bytes.length (Memory.Range.taskSize - address.toNat)
  if count > bounded then
    throw (.input .invalid)
  let some copied := kernel.copyToUser address.toNat (bytes.take count)
    | throw (.input .invalid)
  let reachable := space.accessiblePrefix kernel.backing .write address.toNat bounded
  checkShortCopyFault count reachable
  setKernel copied
  return if count == bytes.length then .completed
    else if count < reachable then .environmentFault else .memoryFault

def writeUserBytesWithCount (address : BitVec 64) (bytes : List UInt8)
    (count : Nat) (checkFullRange : Bool := false) : SysM Bool :=
  return (← writeUserBytesEnd address bytes count checkFullRange) == .completed

def writeUserBytes (address : BitVec 64) (bytes : List UInt8)
    (checkFullRange : Bool := false) : SysM Bool := do
  let .value count ← readAnswer | throw (.input .invalid)
  writeUserBytesWithCount address bytes count checkFullRange

end LinuxUser.Syscalls
