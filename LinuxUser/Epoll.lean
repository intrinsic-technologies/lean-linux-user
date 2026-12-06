import LinuxUser.Poll
import Std

namespace LinuxUser.Epoll

def EPOLLIN : BitVec 32 := Poll.POLLIN.setWidth 32

def EPOLLET : BitVec 32 := 0x80000000

def EPOLLONESHOT : BitVec 32 := 0x40000000

def EPOLLWAKEUP : BitVec 32 := 0x20000000

def EPOLLEXCLUSIVE : BitVec 32 := 0x10000000

def privateBits : BitVec 32 := EPOLLET ||| EPOLLONESHOT ||| EPOLLWAKEUP ||| EPOLLEXCLUSIVE

def exclusiveOkBits : BitVec 32 :=
  (Poll.POLLIN ||| Poll.POLLOUT ||| Poll.POLLERR ||| Poll.POLLHUP).setWidth 32 |||
    EPOLLWAKEUP ||| EPOLLET ||| EPOLLEXCLUSIVE

structure Key where
  file : OpenFileId
  descriptor : Nat
  deriving DecidableEq, BEq

structure Event where
  events : BitVec 32
  data : BitVec 64
  deriving DecidableEq, BEq

structure Interest where
  key : Key
  event : Event
  deriving DecidableEq, BEq

structure Scan where
  candidates : List Key
  deferred : List Key := []
  deriving DecidableEq, BEq

structure State where
  interests : List Interest := []
  pending : List Key := []
  scan : Option Scan := none
  deriving DecidableEq, BEq

def State.find? (state : State) (key : Key) : Option Interest :=
  state.interests.find? (·.key == key)

def State.watches (state : State) (file : OpenFileId) : Bool :=
  state.interests.any (·.key.file == file) ||
  state.pending.any (·.file == file) ||
  state.scan.any fun scan =>
    scan.candidates.any (·.file == file) || scan.deferred.any (·.file == file)

def State.enqueue (state : State) (key : Key) : State :=
  if state.pending.contains key then state else { state with pending := state.pending ++ [key] }

def Interest.matches (interest : Interest) (ready : BitVec 32) : BitVec 32 :=
  interest.event.events &&& ready &&& ~~~privateBits

def State.queue (state : State) (key : Key) : State :=
  match state.scan with
  | none => state.enqueue key
  | some scan =>
    if scan.deferred.contains key then state else
      { state with scan := some { scan with deferred := scan.deferred ++ [key] } }

def anyEvents : BitVec 32 := BitVec.allOnes 32

def State.notify (state : State) (woken : OpenFileId → Bool) (events : BitVec 32) : State :=
  state.interests.foldl (init := state) fun next interest =>
    if woken interest.key.file && interest.matches events != 0 then
      next.queue interest.key
    else next

def State.remove (state : State) (gone : Key → Bool) : State :=
  { interests := state.interests.filter (!gone ·.key)
    pending := state.pending.filter (!gone ·)
    scan := state.scan.map fun scan =>
      { candidates := scan.candidates.filter (!gone ·)
        deferred := scan.deferred.filter (!gone ·) } }

def State.startScan (state : State) : State :=
  { state with pending := [], scan := some { candidates := state.pending } }

def State.finishScan (state : State) : State :=
  match state.scan with
  | none => state
  | some scan =>
    let deferred := scan.deferred.filter fun key =>
      !scan.candidates.contains key && !state.pending.contains key
    { state with pending := scan.candidates ++ deferred ++ state.pending, scan := none }

def State.set (state : State) (key : Key) (event : Event) (ready : BitVec 32) : State :=
  let always := (Poll.POLLERR ||| Poll.POLLHUP).setWidth 32
  let interest := { key, event := { event with events := event.events ||| always } : Interest }
  let interests := if (state.find? key).isSome then
    state.interests.map (fun item => if item.key == key then interest else item)
    else interest :: state.interests
  let next := { state with interests }
  if interest.matches ready != 0 then next.enqueue key else next

def State.delivered (state : State) (interest : Interest) : State :=
  if interest.event.events &&& EPOLLONESHOT != 0 then
    { state with interests := state.interests.map fun item =>
        if item.key == interest.key then
          { item with event.events := item.event.events &&& privateBits }
        else item }
  else if interest.event.events &&& EPOLLET == 0 then state.enqueue interest.key
  else state

structure Progress where
  count : Nat := 0
  faulted : Bool := false
  ready : Option (Key × Event) := none
  timedOut : Bool
  deriving DecidableEq

structure Wait where
  file : OpenFileId
  buffer : BitVec 64
  maxevents : Nat
  deadline : Option Deadline
  scan : Option Progress := none
  deriving DecidableEq

end LinuxUser.Epoll
