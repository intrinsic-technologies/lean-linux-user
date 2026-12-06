import LinuxUser.Syscalls.Socket.Network

namespace LinuxUser.Syscalls.Socket.Shutdown

open Files

def number : BitVec 64 := 48

def SHUT_RD : BitVec 32 := 0
def SHUT_WR : BitVec 32 := 1
def SHUT_RDWR : BitVec 32 := 2

structure Arguments where
  fd : BitVec 32
  how : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32⟩

def execute (args : Arguments) : SysM (BitVec 64) := do
  let some (_, opened) ← openDescription? args.fd | return Errno.EBADF.result
  match ← socketFromFile opened with
  | .error error => return error.result
  | .ok (id, socket) =>
    if args.how.toNat > SHUT_RDWR.toNat then return Errno.EINVAL.result
    let read := args.how != SHUT_WR
    let write := args.how != SHUT_RD
    match socket.protocolState with
    | .vsock (.connecting _) | .vsock (.failed ..) => throw (.gap "AF_VSOCK shutdown during connect")
    | .vsock .unconnected => return Errno.ENOTCONN.result
    | .vsock (.connected peer q) =>
      modifyKernel (·.modifySocket id fun socket => { socket with
        shutdown := ⟨socket.shutdown.read || read, socket.shutdown.write || write⟩
        protocolState := .vsock (.connected peer { q with done := false }) })
      Network.emit id (.vsockShutdown read write)
      return 0

end LinuxUser.Syscalls.Socket.Shutdown
