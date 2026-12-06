import LinuxUser.Memory.AddressSpace
import LinuxUser.Syscalls.Errno

namespace LinuxUser.Syscalls.Files

def pathMax : Nat := 4096

inductive CopyPathAllocation where
  | available
  | outOfMemory

inductive CopyPathError where
  | badAddress
  | nameTooLong
  | outOfMemory
  | emptyPath

def CopyPathError.toErrno : CopyPathError → Errno
  | .badAddress => .EFAULT
  | .nameTooLong => .ENAMETOOLONG
  | .outOfMemory => .ENOMEM
  | .emptyPath => .ENOENT

inductive CopyStringResult where
  | copied (bytes : List UInt8)
  | error (error : CopyPathError)

private def copyStringLoop (space : AddressSpace) (backing : BackingStore) (start : Nat) :
    Nat → Nat → List UInt8 → CopyStringResult
  | 0, _, _ => .error .nameTooLong
  | remaining + 1, offset, reversed =>
    let address := start + offset
    if !AddressSpace.isUserAddress address then .error .badAddress else
    match space.readByte? backing .read address with
    | none => .error .badAddress
    | some byte =>
      if byte = 0 then
        .copied reversed.reverse
      else copyStringLoop space backing start remaining (offset + 1) (byte :: reversed)

def copyString (space : AddressSpace) (backing : BackingStore) (address limit : Nat) :
    CopyStringResult :=
  copyStringLoop space backing address limit 0 []

def copyPath (space : AddressSpace) (backing : BackingStore) (address : Nat)
    (allocation : CopyPathAllocation := .available) : CopyStringResult :=
  match allocation with
  | .outOfMemory => .error .outOfMemory
  | .available =>
    match copyString space backing address pathMax with
    | .copied [] => .error .emptyPath
    | result => result

end LinuxUser.Syscalls.Files
