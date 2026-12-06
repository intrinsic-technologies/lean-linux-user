import LinuxUser.Rseq
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Rseq

def number : BitVec 64 := 334

def RSEQ_FLAG_UNREGISTER : BitVec 32 := 1
def RSEQ_CPU_ID_UNINITIALIZED : BitVec 32 := -1

structure Arguments where
  registration : RseqRegistration
  flags : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨⟨raw.arg1, raw.arg2.setWidth 32, raw.arg4.setWidth 32⟩, raw.arg3.setWidth 32⟩

private def checkRegistration (existing supplied : RseqRegistration) : Option Errno :=
  if existing.address != supplied.address || existing.length != supplied.length then
    some Errno.EINVAL
  else if existing.signature != supplied.signature then some Errno.EPERM
  else none

private def unregister (task : Task) (supplied : RseqRegistration) (flags : BitVec 32) :
    SysM (BitVec 64) := do
  if flags != RSEQ_FLAG_UNREGISTER then return Errno.EINVAL.result
  let some existing := task.rseq | return Errno.EINVAL.result
  if let some error := checkRegistration existing supplied then return error.result
  for (offset, value) in LinuxUser.Rseq.idFields 0 RSEQ_CPU_ID_UNINITIALIZED 0 0 do
    if !(← writeUser32 (existing.address + offset) value) then return Errno.EFAULT.result
  modifyCurrentTask LinuxUser.Rseq.clear
  return 0

private def register (task : Task) (supplied : RseqRegistration) (flags : BitVec 32) :
    SysM (BitVec 64) := do
  if flags != 0 then return Errno.EINVAL.result
  if let some existing := task.rseq then
    return ((checkRegistration existing supplied).getD Errno.EBUSY).result
  let address := supplied.address.toNat
  let size := RseqRegistration.abiSize
  if supplied.length.toNat < size || address % size != 0 then return Errno.EINVAL.result
  if !AddressSpace.isUserRange address supplied.length.toNat then return Errno.EFAULT.result
  let csAddress := supplied.address + LinuxUser.Rseq.csOffset
  let some cs ← readUser64 csAddress | return Errno.EFAULT.result
  if cs != 0 then
    if !(← writeUser64 csAddress 0) then return Errno.EFAULT.result
  if supplied.address != 0 then
    modifyCurrentTask fun task => { task with rseq := some supplied, rseqNotify := true }
  return 0

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let task ← getCurrentTask
  if arguments.flags &&& RSEQ_FLAG_UNREGISTER != 0 then
    unregister task arguments.registration arguments.flags
  else
    register task arguments.registration arguments.flags

end LinuxUser.Syscalls.Rseq
