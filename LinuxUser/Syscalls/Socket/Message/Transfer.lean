import LinuxUser.Syscalls.Files.Iovec
import LinuxUser.Syscalls.Socket.Descriptor
import LinuxUser.Syscalls.Socket.Message

namespace LinuxUser

def SocketTransfer.advance (transfer : SocketTransfer) (count : Nat) : SocketTransfer :=
  { transfer with buffers := Syscalls.Files.advanceBuffers transfer.buffers count
                  remaining := transfer.remaining - count
                  completed := transfer.completed + count }

end LinuxUser

namespace LinuxUser.Syscalls.Socket.Message

open Files

def effectiveFlags (opened : OpenFile) (flags : BitVec 32) : BitVec 32 :=
  if opened.hasFlag OpenFlags.O_NONBLOCK then flags ||| MSG_DONTWAIT else flags

def gather (buffers : List UserBuffer) (count : Nat) : SysM (Option (List UInt8)) := do
  if count != 0 then
    if let [.error error] ← peekAnswers 1 then
      if error == Errno.EFAULT then
        discard readAnswer
        let segment ← match ← peekAnswers 1 with
          | [.value segment] => do discard readAnswer; pure segment
          | _ => pure 0
        discard <| readBuffers buffers count (some segment)
        return none
  let some bytes ← readBuffers buffers count | return none
  if count != 0 then
    unless ← readSucceedsOr Errno.EFAULT do throw (.input .invalid)
  return some bytes

end LinuxUser.Syscalls.Socket.Message
