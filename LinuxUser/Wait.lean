import LinuxUser.Futex
import LinuxUser.Poll
import LinuxUser.Epoll
import LinuxUser.Driver

namespace LinuxUser

inductive WaitTarget where
  | any
  | pid (tid : Tid)
  | stalePid
  deriving DecidableEq

structure UserBuffer where
  address : Nat
  length : Nat
  deriving DecidableEq, BEq

structure SocketTransfer where
  file : OpenFileId
  flags : BitVec 32
  buffers : List UserBuffer
  remaining : Nat
  completed : Nat := 0
  deriving DecidableEq

inductive VsockWait where
  | connect (file : OpenFileId)
  | send (transfer : SocketTransfer)
  | receive (transfer : SocketTransfer)
  deriving DecidableEq

inductive SocketWait where
  | vsock (wait : VsockWait)
  deriving DecidableEq

def SocketWait.references : SocketWait → List OpenFileId
  | .vsock (.connect file) => [file]
  | .vsock (.send transfer) | .vsock (.receive transfer) => [transfer.file]

inductive Wait where
  | futex (wait : FutexWait)
  | eventfdRead (file : OpenFileId) (buffer : BitVec 64)
  | eventfdWrite (file : OpenFileId) (value : BitVec 64)
  | timerfdRead (file : OpenFileId) (buffer : BitVec 64)
  | pipeRead (file : OpenFileId) (buffer : BitVec 64) (count : Nat)
  | pipeWrite (file : OpenFileId) (buffer : BitVec 64) (count written : Nat)
  | pipeReadv (file : OpenFileId) (buffers : List UserBuffer) (count : Nat)
  | pipeWritev (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat)
  | socket (wait : SocketWait)
  | poll (wait : Poll.Wait)
  | epoll (wait : Epoll.Wait)
  | driver (wait : DriverWait)
  | pause
  | child (target : WaitTarget) (status usage : BitVec 64)
  | sleep (sleep : Sleep)
  | mremap (address oldLength newLength flags newAddress : BitVec 64)
  deriving DecidableEq

def Wait.references : Wait → List OpenFileId
  | .futex _ => []
  | .eventfdRead file _ | .eventfdWrite file _ | .timerfdRead file _ | .pipeRead file _ _
  | .pipeWrite file _ _ _ | .pipeReadv file .. | .pipeWritev file .. => [file]
  | .socket wait => wait.references
  | .poll wait => wait.references
  | .epoll wait => [wait.file]
  | .driver wait => wait.references
  | .pause | .sleep _ | .child .. | .mremap .. => []

def Wait.releaseOrder (wait : Wait) (heldElsewhere : OpenFileId → Bool) : List OpenFileId :=
  match wait with
  | .poll wait => Poll.releaseOrder wait.references heldElsewhere
  | .futex _ | .eventfdRead _ _ | .eventfdWrite _ _ | .timerfdRead _ _ | .pipeRead _ _ _
  | .pipeWrite _ _ _ _ | .pipeReadv .. | .pipeWritev .. | .socket _ | .epoll _ | .driver _ | .pause | .child ..
  | .sleep _ | .mremap .. =>
    wait.references.filter (!heldElsewhere ·)

def Wait.openFileIdsInUse (wait : Wait) : List OpenFileId :=
  match wait with
  | .epoll waiting =>
    wait.references ++ ((waiting.scan.bind (·.ready)).map (·.1.file)).toList
  | .futex _ | .eventfdRead _ _ | .eventfdWrite _ _ | .timerfdRead _ _ | .pipeRead _ _ _
  | .pipeWrite _ _ _ _ | .pipeReadv .. | .pipeWritev .. | .socket _ | .poll _ | .driver _ | .pause | .child ..
  | .sleep _ | .mremap .. =>
    wait.references

def Wait.restartBlock (wait : Wait) : Wait :=
  match wait with
  | .poll wait => .poll { wait with references := [] }
  | .sleep timer => .sleep { timer with deadline.nanoseconds := timer.latest, slack := 0 }
  | .driver wait => .driver wait.restartBlock
  | .futex _ | .eventfdRead _ _ | .eventfdWrite _ _ | .timerfdRead _ _ | .pipeRead _ _ _
  | .pipeWrite _ _ _ _ | .pipeReadv .. | .pipeWritev .. | .socket _ | .epoll _ | .pause | .child .. | .mremap .. => wait

end LinuxUser
