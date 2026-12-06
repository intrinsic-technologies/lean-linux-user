import LinuxUser.Time

namespace LinuxUser.Poll

def POLLIN : BitVec 16 := 0x1
def POLLPRI : BitVec 16 := 0x2
def POLLOUT : BitVec 16 := 0x4
def POLLERR : BitVec 16 := 0x8
def POLLHUP : BitVec 16 := 0x10
def POLLNVAL : BitVec 16 := 0x20
def POLLRDNORM : BitVec 16 := 0x40
def POLLRDBAND : BitVec 16 := 0x80
def POLLWRNORM : BitVec 16 := 0x100
def POLLWRBAND : BitVec 16 := 0x200
def POLLMSG : BitVec 16 := 0x400
def POLLRDHUP : BitVec 16 := 0x2000

def POLL_EVENTS : BitVec 16 :=
  POLLIN ||| POLLPRI ||| POLLOUT ||| POLLERR ||| POLLHUP ||| POLLNVAL ||| POLLRDNORM |||
    POLLRDBAND ||| POLLWRNORM ||| POLLWRBAND ||| POLLMSG ||| POLLRDHUP

def readableMask : BitVec 16 := POLLIN ||| POLLRDNORM
def writableMask : BitVec 16 := POLLOUT ||| POLLWRNORM

def DEFAULT_POLLMASK : BitVec 16 := readableMask ||| writableMask

def N_STACK_PPS : Nat := 30

def N_INLINE_POLL_ENTRIES : Nat := (832 - 256) / 64

def releaseOrder (references : List OpenFileId) (heldElsewhere : OpenFileId → Bool) :
    List OpenFileId :=
  let fputs := references.take N_INLINE_POLL_ENTRIES ++
    (references.drop N_INLINE_POLL_ENTRIES).reverse
  go fputs []
where
  go : List OpenFileId → List OpenFileId → List OpenFileId
    | [], stack => stack
    | file :: rest, stack =>
      if rest.contains file || heldElsewhere file then go rest stack
      else go rest (file :: stack)

structure Entry where
  descriptor : BitVec 32
  events : BitVec 16
  deriving DecidableEq

structure Wait where
  entries : List Entry
  address : Nat
  references : List OpenFileId
  deadline : Option Deadline
  deriving DecidableEq

end LinuxUser.Poll
