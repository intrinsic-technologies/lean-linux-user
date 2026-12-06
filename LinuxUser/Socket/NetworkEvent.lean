import LinuxUser.Socket.VsockState

namespace LinuxUser.Socket

inductive NetworkEvent where
  | peerShutdownRead
  | vsockTransportReset
  | connected (space : Nat)
  | received (bytes : List UInt8)
  | peerShutdownWrite
  | closed
  | sendSpace (space : Nat) (pollThreshold : Nat := 1)
  | reset
  | error (error : Syscalls.Errno)
  deriving DecidableEq

inductive NetworkOutput where
  | vsockConnect (peer : VsockAddress)
  | vsockShutdown (read write : Bool)
  | vsockClose
  | stream (bytes : List UInt8)
  deriving DecidableEq

structure ShutdownBits where
  read : Bool := false
  write : Bool := false
  deriving DecidableEq, BEq

end LinuxUser.Socket
