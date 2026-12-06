import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Socket.Sockaddr

namespace LinuxUser.Syscalls.Socket

def socketFromFile (file : OpenFile) : SysM (Except Errno (SocketId × Socket)) := do
  match file.target.testSocket with
  | .is id =>
    let some socket := (← get).kernel.socket? id | throw (.invariant "socket target is absent")
    return .ok (id, socket)
  | .unknown => throw (.gap "socket call on a description outside the model")
  | .isNot => return .error .ENOTSOCK

def heldSocket (file : OpenFileId) : SysM (SocketId × Socket) := do
  let some opened := (← get).kernel.openFiles.openFiles.get? file | throw Stop.heldOpenFileMissing
  let .is id := opened.target.testSocket | throw (.invariant "held file is not a socket")
  let some socket := (← get).kernel.socket? id | throw (.invariant "socket target is absent")
  return (id, socket)

end LinuxUser.Syscalls.Socket
