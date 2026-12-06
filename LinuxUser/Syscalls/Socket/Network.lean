import LinuxUser.Socket.Network
import LinuxUser.Syscalls.Socket.Descriptor

namespace LinuxUser.Syscalls.Socket.Network

open LinuxUser.Socket

def emit (socket : SocketId) (output : NetworkOutput) : SysM Unit :=
  modify fun context => { context with events := context.events ++ [.socketOutput socket output] }

def unmodeledEvent : String := "a network event outside the AF_VSOCK model"

def deliver (id : SocketId) (event : NetworkEvent) : SysM (BitVec 64) := do
  let some socket := (← get).kernel.socket? id | throw (.input .invalid)
  unless event.enabled socket do throw (.environment unmodeledEvent)
  modifyKernel (·.modifySocket id event.effect)
  return 0

end LinuxUser.Syscalls.Socket.Network
