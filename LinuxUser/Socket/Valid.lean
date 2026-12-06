import LinuxUser.FileTable
import LinuxUser.Socket.Network
import LinuxUser.Wait
import LinuxUser.Memory.AddressSpace
import LinuxUser.Syscalls.Socket.Message

namespace LinuxUser.SocketTable

def socketValid (table : SocketTable) (id : SocketId) (sock : Socket) : Bool :=
  id < table.nextSocket && match sock.protocolState with
    | .vsock state =>
      match state with
      | .connected _ q =>
        (!(q.done || q.closing) || (q.peerReadShut && q.peerWriteShut)) &&
        (!q.closing || q.received.isEmpty) &&
        q.received.length ≤ Socket.vsockReceiveCapacity && q.sendSpace ≤ Socket.vsockSendCapacity
      | .failed _ error => !sock.shutdown.read && !sock.shutdown.write && error == .ECONNRESET
      | .unconnected | .connecting _ => !sock.shutdown.read && !sock.shutdown.write

def valid (table : SocketTable) : Bool :=
  table.sockets.toList.all fun (id, sock) => socketValid table id sock

def consistentWith (table : SocketTable) (openFiles : OpenFileTable) : Bool :=
  table.sockets.toList.all fun (id, _) =>
    (openFiles.openFiles.toList.countP fun (_, file) => file.target == .socket id) == 1

def waitSocket? (table : SocketTable) (files : OpenFileTable) (file : OpenFileId) : Option Socket := do
  let opened ← files.openFiles.get? file
  guard (!opened.hasFlag Syscalls.Files.OpenFlags.O_PATH)
  let .socket id := opened.target | none
  table.socket? id

end LinuxUser.SocketTable

namespace LinuxUser

def SocketTransfer.valid (transfer : SocketTransfer) : Bool :=
  transfer.remaining == (transfer.buffers.map (·.length)).sum &&
    transfer.buffers.all fun buffer => AddressSpace.isUserRange buffer.address buffer.length

def SocketWait.valid (table : SocketTable) (files : OpenFileTable) : SocketWait → Bool
  | .vsock (.connect file) => (table.waitSocket? files file).any fun sock =>
    sock.vsockState?.any (· matches .connecting _ | .failed .. | .connected ..)
  | .vsock (.send transfer) | .vsock (.receive transfer) =>
    transfer.valid && transfer.remaining > 0 &&
      transfer.flags &&& Syscalls.Socket.Message.MSG_DONTWAIT == 0 &&
      (table.waitSocket? files transfer.file).any (·.vsockState?.any (· matches .connected ..))

end LinuxUser
