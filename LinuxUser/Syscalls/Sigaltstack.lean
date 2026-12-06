import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Sigaltstack

def number : BitVec 64 := 131

structure Arguments where
  stack : BitVec 64
  oldStack : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2⟩

def decode (bytes : List UInt8) : Signal.AltStack :=
  { address := BitVec.ofNat 64 (littleEndianAt bytes 0 8)
    flags := BitVec.ofNat 32 (littleEndianAt bytes 8 4)
    size := BitVec.ofNat 64 (littleEndianAt bytes 16 8) }

def encode (stack : Signal.AltStack) : List UInt8 :=
  [stack.address, stack.flags.setWidth 64, stack.size].flatMap (littleEndianBytes ·.toNat 8)

def update (old requested : Signal.AltStack) (sp : BitVec 64) : Except Errno Signal.AltStack := do
  if old.onStack sp then throw Errno.EPERM
  let mode := requested.flags &&& ~~~Signal.SS_AUTODISARM
  if mode != 0 && mode != Signal.SS_ONSTACK && mode != Signal.SS_DISABLE then
    throw Errno.EINVAL
  if old == requested then return old
  if mode == Signal.SS_DISABLE then return { requested with address := 0, size := 0 }
  if requested.size < Signal.MINSIGSTKSZ then throw Errno.ENOMEM
  return requested

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let requested ← if arguments.stack == 0 then pure none else do
    let some bytes ← readUserBytes arguments.stack 24 | return Errno.EFAULT.result
    pure (some (decode bytes))
  let task ← getCurrentTask
  let sp := (← getEntryContext).get .rsp
  let old := task.signalStack.reported sp
  if let some requested := requested then
    match update task.signalStack requested sp with
    | .error error => return error.result
    | .ok stack => modifyCurrentTask fun task => { task with signalStack := stack }
  if arguments.oldStack != 0 then
    if !(← writeUserBytes arguments.oldStack (encode old) (checkFullRange := true)) then return Errno.EFAULT.result
  return 0

end LinuxUser.Syscalls.Sigaltstack
