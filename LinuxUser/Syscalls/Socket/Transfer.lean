import LinuxUser.Syscalls.Socket.Vsock

namespace LinuxUser.Syscalls.Socket.Transfer

open Files

def sendtoNumber : BitVec 64 := 44
def recvfromNumber : BitVec 64 := 45

structure Arguments where
  descriptor : BitVec 32
  buffer : BitVec 64
  length : BitVec 64
  flags : BitVec 32
  address : BitVec 64
  addressLength : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2, raw.arg3, raw.arg4.setWidth 32, raw.arg5, raw.arg6⟩

def send (transfer : SocketTransfer) (addressed : Bool := false) : SysM Outcome := do
  let (_, socket) ← heldSocket transfer.file
  match socket.protocolState with
  | .vsock _ =>
    if addressed || transfer.flags &&& ~~~(Message.MSG_DONTWAIT ||| Message.MSG_NOSIGNAL) != 0 then
      throw (.gap "addressed or flagged AF_VSOCK send")
    Vsock.send transfer

def receive (transfer : SocketTransfer) (addressed : Bool := false) : SysM Outcome := do
  let (_, socket) ← heldSocket transfer.file
  match socket.protocolState with
  | .vsock _ =>
    if addressed || transfer.flags &&& ~~~Message.MSG_DONTWAIT != 0 then
      throw (.gap "addressed or flagged AF_VSOCK receive")
    Vsock.receive transfer

def vector (file : OpenFileId) (flags : BitVec 32) (address : BitVec 64) (count : BitVec 32)
    (writing : Bool) : SysM Outcome := do
  match ← importUserIovecs address count.toNat with
  | .failed error => return .returns error.result
  | .empty => return .returns 0
  | .imported iovecs =>
    let transfer := { file, flags, buffers := iovecs.buffers, remaining := iovecs.request }
    if writing then send transfer else receive transfer

private def execute (arguments : Arguments) (sending : Bool) : SysM Outcome := do
  let length := min arguments.length.toNat maxRwCount
  unless AddressSpace.isUserRange arguments.buffer.toNat length do
    return .returns Errno.EFAULT.result
  let some (file, opened) ← openDescription? arguments.descriptor
    | return .returns Errno.EBADF.result
  if let .error error ← socketFromFile opened then return .returns error.result
  let flags := Message.effectiveFlags opened
    (if sending then arguments.flags &&& ~~~Message.MSG_INTERNAL_SENDMSG_FLAGS else arguments.flags)
  let transfer := Stream.scalar file flags arguments.buffer length
  if !sending then return ← receive transfer (arguments.address != 0)
  if arguments.address != 0 then
    let size : BitVec 32 := arguments.addressLength.setWidth 32
    if size.toInt < 0 || size.toNat > sockaddrStorageSize then return .returns Errno.EINVAL.result
    if size != 0 then
      if (← readUserBytes arguments.address size.toNat).isNone then return .returns Errno.EFAULT.result
      if let some error ← readErrorAnswer? [.ENOMEM] then return .returns error.result
  send transfer (arguments.address != 0)

def sendto (arguments : Arguments) : SysM Outcome := execute arguments true

def recvfrom (arguments : Arguments) : SysM Outcome := execute arguments false

end LinuxUser.Syscalls.Socket.Transfer
