import LinuxUser.Syscalls.Socket.Network
import LinuxUser.Syscalls.Socket.Stream

namespace LinuxUser.Syscalls.Socket.Vsock

open LinuxUser.Socket Message Files

private def sockaddrSize : Nat := 16
private def portOffset : Nat := 4
private def cidOffset : Nat := 8
private def flagsOffset : Nat := 12
private def VMADDR_FLAG_TO_HOST : Nat := 1
private def anyPort : BitVec 32 := -1

def decodeAddress (bytes : List UInt8) : Option VsockAddress := do
  guard (bytes.length ≥ sockaddrSize && littleEndianAt bytes 0 familySize == AF_VSOCK.toNat)
  let flags := littleEndianAt bytes flagsOffset 1
  guard (flags ≤ VMADDR_FLAG_TO_HOST)
  return ⟨BitVec.ofNat 32 (littleEndianAt bytes cidOffset 4),
    BitVec.ofNat 32 (littleEndianAt bytes portOffset 4), flags == VMADDR_FLAG_TO_HOST⟩

private def setState (id : SocketId) (state : VsockState) : SysM Unit :=
  modifyKernel (·.modifySocket id ({ · with protocolState := .vsock state }))

private def held (file : OpenFileId) : SysM (SocketId × Socket × VsockState) := do
  let (id, socket) ← heldSocket file
  let .vsock state := socket.protocolState
  return (id, socket, state)

private def signalGap : Stop := .gap "an AF_VSOCK connect with a signal pending"

def resumeConnect (file : OpenFileId) (interrupt : Bool) : SysM Outcome := do
  let (id, _, state) ← held file
  let signalled := interrupt || (← getCurrentTask).signalPending
  match state with
  | .connected _ q =>
    if q.closing && signalled then throw signalGap
    if interrupt then throw (.input .invalid)
    return .returns 0
  | .failed .. | .connecting _ =>
    if signalled then throw signalGap
    if let .failed _ error := state then
      setState id .unconnected
      return .returns error.result
    block (.socket (.vsock (.connect file)))
  | .unconnected => throw (.invariant "an AF_VSOCK connect lost its outstanding request")

private def connectWaits (kernel : KernelData) (file : OpenFileId) : Bool :=
  kernel.tasks.toList.any fun (_, task) => task.heldWait == some (.socket (.vsock (.connect file)))

private def awaitConnection (file : OpenFileId) : SysM Outcome := do
  if (← getCurrentTask).signalPending then throw signalGap
  block (.socket (.vsock (.connect file)))

def requestErrnos (kernel : KernelData) (id : SocketId) : List Errno :=
  let carried := kernel.sockets.sockets.toList.any fun (other, socket) =>
    other != id && socket.vsockState?.any (· matches .connecting _ | .connected ..)
  if carried then [.ENOMEM] else [.ENOMEM, .ENODEV]

def unsentRequestErrnos : List Errno := [.ENETUNREACH, .EADDRNOTAVAIL, .ENODEV]

def unsentRequest : String := "an AF_VSOCK connection request that Linux could not send"

def environmentFaultedReceive : String :=
  "an AF_VSOCK receive that faults after its first byte on a writable buffer"

def connect (file : OpenFileId) (id : SocketId) (socket : Socket) (state : VsockState)
    (bytes : List UInt8) (nonblocking : Bool) : SysM Outcome := do
  if socket.shutdown.read || socket.shutdown.write then return .returns Errno.EINVAL.result
  if state matches .connected .. then return .returns Errno.EISCONN.result
  if connectWaits (← get).kernel file then throw (.gap "overlapping AF_VSOCK connect calls")
  match state with
  | .connecting _ | .failed .. =>
    if nonblocking then return .returns Errno.EALREADY.result
    if let .failed _ error := state then
      setState id .unconnected
      return .returns error.result
    awaitConnection file
  | .unconnected | .connected .. =>
    let some peer := decodeAddress bytes | return .returns Errno.EINVAL.result
    if let some error ← readErrorAnswerOrGap? (requestErrnos (← get).kernel id) unsentRequestErrnos
        unsentRequest then
      return .returns error.result
    setState id (.connecting peer)
    Network.emit id (.vsockConnect peer)
    if nonblocking then return .returns Errno.EINPROGRESS.result
    awaitConnection file

private def waitFor (transfer : SocketTransfer) (wait : VsockWait) : SysM Outcome := do
  if transfer.flags &&& MSG_DONTWAIT != 0 then return Stream.stopped transfer.completed .EAGAIN
  if (← getCurrentTask).signalPending then return Stream.stopped transfer.completed .ERESTARTSYS
  block (.socket (.vsock wait))

def send (transfer : SocketTransfer) : SysM Outcome := do
  let (id, socket, state) ← held transfer.file
  let .connected peer q := state | return .returns Errno.ENOTCONN.result
  if socket.shutdown.write || q.peerReadShut then
    return ← Stream.brokenPipe transfer.completed transfer.flags
  if peer.port == anyPort then return .returns Errno.EDESTADDRREQ.result
  let mut next := transfer
  let mut space := q.sendSpace
  for _ in [:(min transfer.remaining space + vsockMaxPacket - 1) / vsockMaxPacket] do
    let size := min vsockMaxPacket (min next.remaining space)
    if let some error ← readErrorAnswer? [.ENOMEM] then return Stream.stopped next.completed error
    let some bytes ← gather next.buffers size | return Stream.stopped next.completed .ENOMEM
    Network.emit id (.stream bytes)
    next := next.advance size
    space := space - size
    setState id (.connected peer { q with sendSpace := space })
  if next.remaining == 0 then return .returns (BitVec.ofNat 64 next.completed)
  waitFor next (.send next)

def receive (transfer : SocketTransfer) (resuming := false) : SysM Outcome := do
  let (id, socket, state) ← held transfer.file
  let .connected peer q := state | return .returns Errno.ENOTCONN.result
  if !resuming && q.closing then
    return .returns (if q.done then 0 else Errno.ENOTCONN.result)
  if (!resuming && socket.shutdown.read) || transfer.remaining == 0 then return .returns 0
  if q.received.isEmpty then
    if socket.shutdown.read || q.peerWriteShut then return .returns 0
    return ← waitFor transfer (.receive transfer)
  let count := min transfer.remaining q.received.length
  let copied ← readCount
  if copied > count then throw (.input .invalid)
  let ended ← scatterWithCount transfer.buffers (q.received.take count) copied
  if copied == count then
    setState id (.connected peer { q with received := q.received.drop count })
    return .returns (BitVec.ofNat 64 count)
  if copied != 0 then
    if ended == .environmentFault then throw (.environment environmentFaultedReceive)
    throw (.gap "an AF_VSOCK receive that faults after its first byte")
  if socket.shutdown.read then return .returns 0
  return .returns Errno.EFAULT.result

def resumeTransfer (transfer : SocketTransfer) (sending interrupt : Bool) : SysM Outcome := do
  if (← getCurrentTask).signalPending then
    if !interrupt then throw (.input .invalid)
    unless sending do
      let (_, socket, _) ← held transfer.file
      if socket.shutdown.read then return .returns 0
    return Stream.stopped transfer.completed .ERESTARTSYS
  if sending then send transfer else receive transfer true

end LinuxUser.Syscalls.Socket.Vsock
