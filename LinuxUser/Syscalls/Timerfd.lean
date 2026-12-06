import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Time.Operations
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Timerfd

def createNumber : BitVec 64 := 283
def settimeNumber : BitVec 64 := 286

def TFD_NONBLOCK : BitVec 32 := Files.OpenFlags.O_NONBLOCK
def TFD_CLOEXEC : BitVec 32 := Files.OpenFlags.O_CLOEXEC
def TFD_TIMER_ABSTIME : BitVec 32 := 1
def TFD_TIMER_CANCEL_ON_SET : BitVec 32 := 2

def itimerspecSize : Nat := 32

def clocks : List Nat := [0, 1, 7, 8, 9]

def CLOCK_MONOTONIC : Nat := 1

def create (clockid flags : BitVec 32) : SysM (BitVec 64) := do
  if flags &&& ~~~(TFD_NONBLOCK ||| TFD_CLOEXEC) != 0 || !clocks.contains clockid.toNat then
    return Errno.EINVAL.result
  if clockid.toNat != CLOCK_MONOTONIC then
    throw (.gap "timerfd on a clock other than CLOCK_MONOTONIC")
  Files.createDescriptor (.timerfd {}) (Files.OpenFlags.O_RDWR ||| flags)

private def getState (file : OpenFileId) : SysM LinuxUser.Timerfd.State := do
  let some opened := (← get).kernel.openFiles.openFiles.get? file | throw .heldOpenFileMissing
  match opened.target.testTimerfd with
  | .is state => return state
  | .isNot | .unknown =>
    throw (.invariant "the open description a blocked timerfd read waits on is not a timerfd")

private def setState (file : OpenFileId) (state : LinuxUser.Timerfd.State) : SysM Unit :=
  modify fun context => { context with kernel.openFiles.openFiles :=
    context.kernel.openFiles.openFiles.modify file fun opened =>
      { opened with target := .timerfd state } }

private def lookup (fd : BitVec 32) :
    SysM (Except Errno (OpenFileId × LinuxUser.Timerfd.State)) := do
  let some (file, opened) ← Files.openDescription? fd | return .error Errno.EBADF
  match opened.target.testTimerfd with
  | .is state => return .ok (file, state)
  | .isNot => return .error Errno.EINVAL
  | .unknown => throw (.gap "timerfd_settime on a descriptor outside the model")

private def forward (state : LinuxUser.Timerfd.State) (deadline : Deadline) :
    SysM (Nat × Deadline) := do
  if state.interval < LinuxUser.Timerfd.longestTick then
    throw (.gap "the expirations of a periodic timer whose interval is under 10 ms")
  let now ← Time.readAtOrAfter deadline
  let (count, next) :=
    LinuxUser.Timerfd.forward deadline.nanoseconds now.toNanoseconds state.interval
  return (count, { deadline with nanoseconds := next })

private def remaining (state : LinuxUser.Timerfd.State) : SysM Nat := do
  let deadline ← match state.timer with
    | .idle => return 0
    | .armed deadline => pure deadline
    | .expired deadline =>
      if state.interval == 0 then return 0
      pure (← forward state deadline).2
  return (deadline.nanoseconds - (← Time.readTime deadline.clock).toNanoseconds).toNat

private def toTimeSpec (nanoseconds : Nat) : TimeSpec :=
  ⟨BitVec.ofNat 64 (nanoseconds / 1000000000), nanoseconds % 1000000000⟩

private def writeSetting (address : BitVec 64) (interval value : Nat) : SysM Bool := do
  if !(← writeUserBytes address (toTimeSpec interval).encode) then return false
  writeUserBytes (address + 16) (toTimeSpec value).encode

def settime (fd flags : BitVec 32) (new old : BitVec 64) : SysM (BitVec 64) := do
  let some interval ← readUserTimeSpec new | return Errno.EFAULT.result
  let some value ← readUserTimeSpec (new + 16) | return Errno.EFAULT.result
  let valid := fun (time : TimeSpec) => time.valid && time.seconds.toInt ≥ 0
  if flags &&& ~~~(TFD_TIMER_ABSTIME ||| TFD_TIMER_CANCEL_ON_SET) != 0 || !valid interval ||
      !valid value then
    return Errno.EINVAL.result
  let (file, state) ← match ← lookup fd with
    | .ok found => pure found
    | .error error => return error.result
  if flags &&& TFD_TIMER_ABSTIME != 0 then throw (.gap "timerfd_settime with TFD_TIMER_ABSTIME")
  let previous ← if old == 0 then pure none else some <$> remaining state
  let timer ← if value.toKtime == 0 then pure LinuxUser.Timerfd.Timer.idle else do
    let now ← Time.readTime .monotonic
    if now.seconds.toInt < 0 then throw (.input .invalid)
    pure (.armed ⟨.monotonic, LinuxUser.Timerfd.addSafe value.toKtime now.toKtime⟩)
  setState file { interval := interval.toKtime.toNat, timer }
  if let some value := previous then
    if !(← writeSetting old state.interval value) then return Errno.EFAULT.result
  return 0

def expirationCountSize : Nat := 8

structure ReadChoice where
  copied : Nat
  within : copied ≤ expirationCountSize
  deriving DecidableEq

def ReadChoice.toAnswers (choice : ReadChoice) : List Answer := [.value choice.copied]

def ReadChoice.ofCount (count : Nat) : SysM ReadChoice := do
  if within : count ≤ expirationCountSize then return ⟨count, within⟩
  throw (.input .invalid)

def ReadChoice.read : SysM ReadChoice := do ofCount (← readCount)

private def readExpirations (file : OpenFileId) (state : LinuxUser.Timerfd.State)
    (buffer : BitVec 64) : SysM Outcome := do
  let .expired deadline := state.timer | block (.timerfdRead file buffer)
  let (count, timer) ← if state.interval == 0 then pure (1, LinuxUser.Timerfd.Timer.idle) else do
    let (count, next) ← forward state deadline
    pure (count, .armed next)
  setState file { state with timer }
  let copied ← readCount
  discard (writeUserBytesWithCount buffer (littleEndianBytes count expirationCountSize) copied)
  let { copied, .. } ← ReadChoice.ofCount copied
  return .returns (if copied == 0 then Errno.EFAULT.result else BitVec.ofNat 64 copied)

def resumeRead (file : OpenFileId) (buffer : BitVec 64) : SysM Outcome := do
  readExpirations file (← getState file) buffer

def interrupt (file : OpenFileId) : SysM Outcome := do
  if (← getState file).timer matches .expired _ then throw (.input .invalid)
  return .returns Errno.ERESTARTSYS.result

def read (file : OpenFileId) (opened : OpenFile) (state : LinuxUser.Timerfd.State)
    (buffer count : BitVec 64) : SysM Outcome := do
  if count.toNat < expirationCountSize then return .returns Errno.EINVAL.result
  if !(state.timer matches .expired _) && opened.hasFlag TFD_NONBLOCK then
    return .returns Errno.EAGAIN.result
  readExpirations file state buffer

def expire (file : OpenFileId) (state : LinuxUser.Timerfd.State) : SysM (BitVec 64) := do
  let .armed deadline := state.timer | throw (.input .invalid)
  discard (Time.readAtOrAfter deadline)
  setState file { state with timer := .expired deadline }
  modifyKernel (·.notifyReady file Epoll.EPOLLIN)
  return 0

end LinuxUser.Syscalls.Timerfd
