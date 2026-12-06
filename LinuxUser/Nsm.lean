import LinuxUser.Syscalls.Ioctl.Vfs
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Nsm

open Syscalls

def rawSize : Nat := 4 * wordSize
def NSM_IOCTL_RAW : BitVec 64 := 0xc0200a00

def failureErrnos : List Errno := [.ENOMEM, .ENOSPC, .EIO, .ETIMEDOUT, .ENODATA]

inductive Choice (capacity : Nat) where
  | response (bytes : List UInt8) (fits : bytes.length ≤ min responseMax capacity)
  | failed (error : Errno) (allowed : error ∈ failureErrnos)

def Choice.toAnswers {capacity : Nat} : Choice capacity → List Answer
  | .response bytes _ => [.bytes bytes]
  | .failed error _ => [.error error]

def Choice.read (capacity : Nat) : SysM (Choice capacity) := do
  match ← readAnswer with
  | .error error => if allowed : error ∈ failureErrnos then return .failed error allowed
  | .bytes bytes => if fits : bytes.length ≤ min responseMax capacity then return .response bytes fits
  | _ => pure ()
  throw (.input .invalid)

def ioctl (request address : BitVec 64) : SysM (BitVec 64) := do
  if Ioctl.handledByVfs request then throw (.gap "generic VFS ioctl on an NSM file")
  if request != NSM_IOCTL_RAW then return Errno.EINVAL.result
  let some raw ← readUserBytes address rawSize | return Errno.EFAULT.result
  let word := fun (i : Nat) => littleEndianAt raw (i * wordSize) wordSize
  let requestLength := word 1
  if requestLength > requestMax then return Errno.EMSGSIZE.result
  let some message ← readUserBytes (BitVec.ofNat 64 (word 0)) requestLength | return Errno.EFAULT.result
  modifyKernel fun k => { k with drivers.nsmRequests := k.drivers.nsmRequests.push message }
  match ← Choice.read (word 3) with
  | .failed error _ => return error.result
  | .response response _ =>
    unless response.isEmpty do
      unless ← writeUserBytes (BitVec.ofNat 64 (word 2)) response (checkFullRange := true) do
        return Errno.EFAULT.result
    let result := raw.take (3 * wordSize) ++ littleEndianBytes response.length wordSize
    return if ← writeUserBytes address result then 0 else Errno.EFAULT.result

end LinuxUser.Nsm
