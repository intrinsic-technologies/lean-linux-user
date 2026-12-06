import LinuxUser.Syscalls.Files.Descriptor

namespace LinuxUser.Syscalls.Files

structure ReadAccess {kernel : KernelData} {table : FileTable}
    (d : DescriptorContext kernel table) : Type where
  readable : OpenFile.Readable d.openFile

structure ReadBuffer {kernel : KernelData} {table : FileTable} (d : DescriptorContext kernel table)
    (buffer count : Nat) : Type extends ReadAccess d where
  inUserRange : AddressSpace.isUserRange buffer count = true

structure WriteAccess {kernel : KernelData} {table : FileTable}
    (d : DescriptorContext kernel table) : Type where
  writable : OpenFile.Writable d.openFile

structure WriteBuffer {kernel : KernelData} {table : FileTable} (d : DescriptorContext kernel table)
    (buffer count : Nat) : Type extends WriteAccess d where
  inUserRange : AddressSpace.isUserRange buffer count = true

def transferSupport {kernel : KernelData} {table : FileTable} (call : String)
    (d : DescriptorContext kernel table) (field : OpenTarget.Properties → TransferSupport) :
    SysM TransferSupport := do
  let some properties := d.openFile.target.properties
    | throw (.gap (d.openFile.target.unmodeledTransferReason call))
  match field properties with
  | .unmodeled => throw (.gap (d.openFile.target.unmodeledTransferReason call))
  | support => pure support

def checkRead {kernel : KernelData} {table : FileTable} (call : String)
    (d : DescriptorContext kernel table) (buffer count : Nat) :
    SysM (Except (BitVec 64) (ReadBuffer d buffer count)) := do
  let some readable := OpenFile.readable? d.openFile | return .error Errno.EBADF.result
  if let .absent ← transferSupport call d (·.readSupport) then return .error Errno.EINVAL.result
  if inUserRange : AddressSpace.isUserRange buffer count = true then
    return .ok { readable := readable.down, inUserRange }
  else return .error Errno.EFAULT.result

def checkWrite {kernel : KernelData} {table : FileTable} (call : String)
    (d : DescriptorContext kernel table) (buffer count : Nat) :
    SysM (Except (BitVec 64) (WriteBuffer d buffer count)) := do
  let some writable := OpenFile.writable? d.openFile | return .error Errno.EBADF.result
  if let .absent ← transferSupport call d (·.writeSupport) then return .error Errno.EINVAL.result
  if inUserRange : AddressSpace.isUserRange buffer count = true then
    return .ok { writable := writable.down, inUserRange }
  else return .error Errno.EFAULT.result

def checkReadVector {kernel : KernelData} {table : FileTable} (call : String)
    (d : DescriptorContext kernel table) : SysM (Except (BitVec 64) (ReadAccess d)) := do
  let some readable := OpenFile.readable? d.openFile | return .error Errno.EBADF.result
  if let .absent ← transferSupport call d (·.readvSupport) then return .error Errno.EINVAL.result
  return .ok { readable := readable.down }

def checkWriteVector {kernel : KernelData} {table : FileTable} (call : String)
    (d : DescriptorContext kernel table) : SysM (Except (BitVec 64) (WriteAccess d)) := do
  let some writable := OpenFile.writable? d.openFile | return .error Errno.EBADF.result
  if let .absent ← transferSupport call d (·.writevSupport) then return .error Errno.EINVAL.result
  return .ok { writable := writable.down }

def checkPositionalRead {kernel : KernelData} {table : FileTable} (call : String)
    (d : DescriptorContext kernel table) (buffer count : Nat) :
    SysM (Except (BitVec 64) (ReadBuffer d buffer count)) := do
  if let .absent ← transferSupport call d (·.preadSupport) then return .error Errno.ESPIPE.result
  checkRead call d buffer count

def checkPositionalWrite {kernel : KernelData} {table : FileTable} (call : String)
    (d : DescriptorContext kernel table) (buffer count : Nat) :
    SysM (Except (BitVec 64) (WriteBuffer d buffer count)) := do
  if let .absent ← transferSupport call d (·.pwriteSupport) then return .error Errno.ESPIPE.result
  checkWrite call d buffer count

end LinuxUser.Syscalls.Files
