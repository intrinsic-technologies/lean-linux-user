import LinuxUser.FileSystem.FileMetadata
import LinuxUser.Socket.NetworkEvent
import Std.Data.TreeMap

namespace LinuxUser

abbrev SocketId := Nat

namespace Socket

def AF_MAX : BitVec 32 := 46
def SOCK_MAX : BitVec 32 := 11
def SOCK_STREAM : BitVec 32 := 1
def SOCK_DGRAM : BitVec 32 := 2
def SOCK_SEQPACKET : BitVec 32 := 5

inductive ProtocolState where
  | vsock (state : VsockState)
  deriving DecidableEq, BEq

end Socket

structure Socket where
  protocolState : Socket.ProtocolState
  inodeOwner : Option (UserId × GroupId) := none
  shutdown : Socket.ShutdownBits := {}
  deriving DecidableEq, BEq

structure SocketTable where
  sockets : Std.TreeMap SocketId Socket compare := {}
  nextSocket : SocketId := 0

namespace Socket

def vsockState? (socket : Socket) : Option VsockState :=
  match socket.protocolState with
  | .vsock state => some state

end Socket

namespace SocketTable

def empty : SocketTable := {}

def socket? (table : SocketTable) (id : SocketId) : Option Socket := table.sockets.get? id

def modify (table : SocketTable) (id : SocketId) (f : Socket → Socket) : SocketTable :=
  { table with sockets := table.sockets.modify id f }

def allocate (table : SocketTable) (socket : Socket) : SocketId × SocketTable :=
  let id := table.nextSocket
  (id, { table with sockets := table.sockets.insert id socket, nextSocket := id + 1 })

end SocketTable

end LinuxUser
