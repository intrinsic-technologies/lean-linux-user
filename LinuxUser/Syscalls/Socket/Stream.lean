import LinuxUser.Syscalls.Tkill
import LinuxUser.Syscalls.Socket.Message.Transfer

namespace LinuxUser.Syscalls.Socket.Stream

open Message

def stopped (completed : Nat) (error : Errno) : Outcome :=
  .returns (if completed == 0 then error.result else BitVec.ofNat 64 completed)

def brokenPipe (completed : Nat) (flags : BitVec 32) : SysM Outcome := do
  if completed == 0 && flags &&& MSG_NOSIGNAL == 0 then
    match ← Tkill.send (← getCurrent) (← getCurrentTask) Signal.SIGPIPE Signal.SI_USER with
    | .returns _ => pure ()
    | outcome => return outcome
  return stopped completed Errno.EPIPE

def scalar (file : OpenFileId) (flags : BitVec 32) (buffer : BitVec 64) (length : Nat) :
    SocketTransfer :=
  { file, flags, buffers := [⟨buffer.toNat, length⟩], remaining := length }

end LinuxUser.Syscalls.Socket.Stream
