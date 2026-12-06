import LinuxUser.Syscalls.Socket.Descriptor
import LinuxUser.Syscalls.Socket.Flags

namespace LinuxUser.Syscalls.Socket.Create

open Files

def number : BitVec 64 := 41

structure Arguments where
  family : BitVec 32
  type : BitVec 32
  protocol : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32, raw.arg3.setWidth 32⟩

def Arguments.badFlags (arguments : Arguments) : Bool :=
  arguments.type &&& ~~~SOCK_TYPE_MASK &&& ~~~(SOCK_CLOEXEC ||| SOCK_NONBLOCK) != 0

def Arguments.baseType (arguments : Arguments) : BitVec 32 := arguments.type &&& SOCK_TYPE_MASK

def Arguments.closeOnExec (arguments : Arguments) : Bool := arguments.type &&& SOCK_CLOEXEC != 0

def Arguments.status (arguments : Arguments) : BitVec 32 :=
  OpenFlags.O_RDWR ||| (arguments.type &&& SOCK_NONBLOCK)

def setupErrnos (kernel : KernelData) : List Errno :=
  if kernel.sockets.sockets.isEmpty then [.ENFILE, .EAFNOSUPPORT] else [.ENFILE]

def fileAllocationErrnos : List Errno := [.ENOMEM, .ENFILE]

def unmodeledFileFailure : String :=
  "socket fails to allocate its file after reserving a descriptor"

def sockCreate (arguments : Arguments) : SysM (Except Errno Socket) := do
  if arguments.family ≥ Socket.AF_MAX then return .error .EAFNOSUPPORT
  if arguments.baseType ≥ Socket.SOCK_MAX then return .error .EINVAL
  if arguments.family != Socket.AF_VSOCK then throw (.gap "unmodeled socket family")
  if let some error ← readErrorAnswer? (setupErrnos (← get).kernel) then return .error error
  if arguments.protocol != 0 && arguments.protocol != Socket.AF_VSOCK then
    return .error .EPROTONOSUPPORT
  if arguments.baseType == Socket.SOCK_DGRAM ||
      arguments.baseType == Socket.SOCK_SEQPACKET then
    throw (.gap "AF_VSOCK datagram or seqpacket")
  unless arguments.baseType == Socket.SOCK_STREAM do return .error .ESOCKTNOSUPPORT
  if let some error ← readErrorAnswer? [.ENOMEM] then return .error error
  return .ok { protocolState := .vsock .unconnected }

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.badFlags then return Errno.EINVAL.result
  match ← sockCreate arguments with
  | .error error => return error.result
  | .ok created =>
    let table ← getFileTable
    let limit := (← Files.resourceLimit RLIMIT_NOFILE).soft.toNat
    match ← Files.DescriptorReservationChoice.read table limit (← get).kernel.descriptorCeilingNat 0 with
    | .failed failure => return failure.error.toErrno.result
    | .reserved reservation =>
      let task ← getCurrentTask
      discard <| readErrorAnswerOrGap? [] fileAllocationErrnos unmodeledFileFailure
      let kernel := (← get).kernel
      let created := { created with
        inodeOwner := some (task.credentials.fsuid, task.credentials.fsgid) }
      let (id, sockets) := kernel.sockets.allocate created
      setKernel <| { kernel with sockets }.installOpenFile task.fileTable reservation.descriptor
        { target := .socket id, offset := 0, status := arguments.status } arguments.closeOnExec
      return BitVec.ofNat 64 reservation.descriptor

end LinuxUser.Syscalls.Socket.Create
