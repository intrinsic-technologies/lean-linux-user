import LinuxUser.Syscalls.SendSignal

namespace LinuxUser.Syscalls.Tkill

def number : BitVec 64 := 200

structure Arguments where
  tid : BitVec 32
  signal : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2.setWidth 32⟩

def send (target : Tid) (receiver : Task) (signal : Nat) (code : BitVec 32 := Signal.SI_TKILL) :
    SysM Outcome := do
  match ← SendSignal.prepare target receiver signal code with
  | .dropped result => return .returns result
  | .fatal => SendSignal.killCaller (← getCurrentTask).process signal
  | .queued info =>
    SendSignal.queue target info
    return .returns 0

def sendSpecific (group : Option (BitVec 32)) (arguments : Arguments) : SysM Outcome := do
  if arguments.tid.toInt ≤ 0 then return .returns Errno.EINVAL.result
  let sender ← getCurrentTask
  let kernel := (← get).kernel
  let target : Tid := ⟨arguments.tid.toNat⟩
  let own := group.map (·.toNat == sender.process.val)
  let signal := arguments.signal.toNat
  let some receiver := kernel.task? target
    | if target == sender.process.leaderTid then
        if own == some false then return .returns Errno.ESRCH.result
        else return .returns (if signal > Signal.NSIG then Errno.EINVAL.result else 0)
      else if own == some true || target.val ≥ pidMaxLimit then return .returns Errno.ESRCH.result
      else throw (.gap "signalling a thread outside the model")
  if receiver.process != sender.process then
    if group.any (·.toNat != receiver.process.val) then return .returns Errno.ESRCH.result
    throw (.gap "signalling another process")
  if own == some false then return .returns Errno.ESRCH.result
  if signal > Signal.NSIG then return .returns Errno.EINVAL.result
  if signal == 0 then return .returns 0
  send target receiver signal

def execute (arguments : Arguments) : SysM Outcome :=
  sendSpecific none arguments

end LinuxUser.Syscalls.Tkill
