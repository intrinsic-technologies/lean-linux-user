import LinuxUser.Syscalls.Errno

namespace LinuxUser.Socket

def AF_VSOCK : BitVec 32 := 40

structure VsockAddress where
  cid : BitVec 32
  port : BitVec 32
  toHost : Bool := false
  deriving DecidableEq, BEq

structure VsockStream where
  received : List UInt8 := []
  sendSpace : Nat := 0
  peerReadShut : Bool := false
  peerWriteShut : Bool := false
  closing : Bool := false
  done : Bool := false
  deriving DecidableEq, BEq

inductive VsockState where
  | unconnected
  | connecting (peer : VsockAddress)
  | failed (peer : VsockAddress) (error : Syscalls.Errno)
  | connected (peer : VsockAddress) (stream : VsockStream)
  deriving DecidableEq, BEq

def vsockMaxPacket : Nat := 64 * 1024

def vsockReceiveCapacity : Nat := 256 * 1024

def vsockSendCapacity : Nat := vsockReceiveCapacity

end LinuxUser.Socket
