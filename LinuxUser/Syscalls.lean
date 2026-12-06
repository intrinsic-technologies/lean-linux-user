import LinuxUser.Syscalls.Epoll
import LinuxUser.Syscalls.Pipe
import LinuxUser.Syscalls.Socket.Create
import LinuxUser.Syscalls.Socket.Connect
import LinuxUser.Syscalls.Socket.Shutdown
import LinuxUser.Syscalls.Socket.Transfer
import LinuxUser.Syscalls.RtSigaction
import LinuxUser.Syscalls.RtSigreturn
import LinuxUser.Syscalls.Sigaltstack
import LinuxUser.Syscalls.RtSigprocmask
import LinuxUser.Syscalls.SchedSetscheduler
import LinuxUser.Syscalls.SchedYield
import LinuxUser.Syscalls.SchedGetaffinity
import LinuxUser.Syscalls.Pause
import LinuxUser.Syscalls.RestartSyscall
import LinuxUser.Syscalls.Fork
import LinuxUser.Syscalls.Execve
import LinuxUser.Syscalls.Futex
import LinuxUser.Syscalls.Getrandom
import LinuxUser.Syscalls.Sysinfo
import LinuxUser.Syscalls.Prctl
import LinuxUser.Syscalls.Exit
import LinuxUser.Syscalls.SetRobustList
import LinuxUser.Syscalls.Rseq
import LinuxUser.Syscalls.Wait4
import LinuxUser.Syscalls.ExitGroup
import LinuxUser.Syscalls.Time.ClockGettime
import LinuxUser.Syscalls.Time.Gettimeofday
import LinuxUser.Syscalls.Time.Nanosleep
import LinuxUser.Syscalls.Prlimit64
import LinuxUser.Syscalls.Getrlimit
import LinuxUser.Syscalls.Memory.Brk
import LinuxUser.Syscalls.Memory.Mprotect
import LinuxUser.Syscalls.Memory.Mremap
import LinuxUser.Syscalls.Memory.Madvise
import LinuxUser.Syscalls.Memory.Msync
import LinuxUser.Syscalls.Memory.Mincore
import LinuxUser.Syscalls.Memory.Mlock
import LinuxUser.Syscalls.Memory.Munlock
import LinuxUser.Syscalls.ArchPrctl
import LinuxUser.Syscalls.Getpid
import LinuxUser.Syscalls.Gettid
import LinuxUser.Syscalls.Tgkill
import LinuxUser.Syscalls.Kill
import LinuxUser.Syscalls.Getppid
import LinuxUser.Syscalls.Setresid
import LinuxUser.Syscalls.Getuid
import LinuxUser.Syscalls.Geteuid
import LinuxUser.Syscalls.Getgid
import LinuxUser.Syscalls.Getegid
import LinuxUser.Syscalls.Umask
import LinuxUser.Syscalls.Files.Open
import LinuxUser.Syscalls.Files.Openat
import LinuxUser.Syscalls.Files.Access
import LinuxUser.Syscalls.Files.Close
import LinuxUser.Syscalls.Files.Stat
import LinuxUser.Syscalls.Files.Fstat
import LinuxUser.Syscalls.Files.Lstat
import LinuxUser.Syscalls.Files.Newfstatat
import LinuxUser.Syscalls.Files.Readlink
import LinuxUser.Syscalls.Files.Dup
import LinuxUser.Syscalls.Files.Dup2
import LinuxUser.Syscalls.Files.Dup3
import LinuxUser.Syscalls.Files.Getcwd
import LinuxUser.Syscalls.Files.Fdatasync
import LinuxUser.Syscalls.Files.Fsync
import LinuxUser.Syscalls.Files.Fadvise64
import LinuxUser.Syscalls.Files.Fcntl
import LinuxUser.Syscalls.Files.Ftruncate
import LinuxUser.Syscalls.Files.Fchmod
import LinuxUser.Syscalls.Files.Fchown
import LinuxUser.Syscalls.Files.Utimensat
import LinuxUser.Syscalls.Files.Fallocate
import LinuxUser.Syscalls.Files.MemfdCreate
import LinuxUser.Syscalls.Files.Poll
import LinuxUser.Syscalls.Files.Pread64
import LinuxUser.Syscalls.Files.Pwrite64
import LinuxUser.Syscalls.Files.Lseek
import LinuxUser.Syscalls.Files.Read
import LinuxUser.Syscalls.Files.Readv
import LinuxUser.Syscalls.Files.Write
import LinuxUser.Syscalls.Files.Writev
import LinuxUser.Syscalls.Memory.Mmap
import LinuxUser.Syscalls.Memory.Munmap
import LinuxUser.Syscalls.SetTidAddress
import LinuxUser.Syscalls.Seccomp
import LinuxUser.Syscalls.Ioctl
import LinuxUser.Driver.Operations
import LinuxUser.Driver.Wait

namespace LinuxUser.Syscalls

def catalog : List (BitVec 64 × Handler) :=
  [(Files.Read.number, fun raw => growingStacks (Files.Read.execute (Files.Read.Arguments.decode raw))),
   (Files.Write.number, fun raw => growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw))),
   (Files.Readv.number, fun raw => growingStacks (Files.Readv.execute (Files.Readv.Arguments.decode raw))),
   (Files.Writev.number, fun raw => growingStacks (Files.Writev.execute (Files.Writev.Arguments.decode raw))),
   (SchedSetscheduler.number, Handler.returning fun raw => growingStacks (SchedSetscheduler.execute (SchedSetscheduler.Arguments.decode raw))),
   (SchedYield.number, Handler.returning fun _ => SchedYield.execute),
   (SchedGetaffinity.number, Handler.returning fun raw => growingStacks (SchedGetaffinity.execute (SchedGetaffinity.Arguments.decode raw))),
   (Pause.number, fun _ => Pause.execute),
   (RestartSyscall.number, fun _ => growingStacks RestartSyscall.execute),
   (Futex.number, fun raw => growingStacks (Futex.execute (Futex.Arguments.decode raw))),
   (Fork.number, Handler.returning fun _ => Fork.execute),
   (Execve.number, fun raw => growingStacks (Execve.execute raw)),
   (Clone.number, Handler.returning fun raw => Clone.execute (Clone.Arguments.decode raw)),
   (Files.Open.number, Handler.returning fun raw => growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))),
   (Files.Access.number, Handler.returning fun raw => growingStacks (Files.Access.execute (Files.Access.Arguments.decode raw))),
   (Rseq.number, Handler.returning fun raw => growingStacks (Rseq.execute (Rseq.Arguments.decode raw))),
   (Files.Close.number, Handler.returning fun raw => Files.Close.execute (Files.Close.Arguments.decode raw)),
   (Files.Stat.number, Handler.returning fun raw => growingStacks (Files.Stat.execute (Files.Stat.Arguments.decode raw))),
   (Files.Fstat.number, Handler.returning fun raw => growingStacks (Files.Fstat.execute (Files.Fstat.Arguments.decode raw))),
   (Files.Lstat.number, Handler.returning fun raw => growingStacks (Files.Lstat.execute (Files.Lstat.Arguments.decode raw))),
   (Files.Openat.number, Handler.returning fun raw => growingStacks (Files.Openat.execute (Files.Openat.Arguments.decode raw))),
   (Files.Newfstatat.number, Handler.returning fun raw => growingStacks (Files.Newfstatat.execute (Files.Newfstatat.Arguments.decode raw))),
   (Files.Readlink.number, Handler.returning fun raw => growingStacks (Files.Readlink.execute (Files.Readlink.Arguments.decode raw))),
   (RtSigreturn.number, fun _ => growingStacks (RtSigreturn.execute)),
   (RtSigaction.number, Handler.returning fun raw => growingStacks (RtSigaction.execute (RtSigaction.Arguments.decode raw))),
   (Sigaltstack.number, Handler.returning fun raw => growingStacks (Sigaltstack.execute (Sigaltstack.Arguments.decode raw))),
   (RtSigprocmask.number, Handler.returning fun raw => growingStacks (RtSigprocmask.execute (RtSigprocmask.Arguments.decode raw))),
   (Time.ClockGettime.number, Handler.returning fun raw => growingStacks (Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode raw))),
   (Time.Gettimeofday.number, Handler.returning fun raw => growingStacks (Time.Gettimeofday.execute (Time.Gettimeofday.Arguments.decode raw))),
   (Time.Nanosleep.nanosleepNumber, fun raw => growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.nanosleep raw))),
   (Time.Nanosleep.clockNanosleepNumber, fun raw => growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw))),
   (Prctl.number, Handler.returning fun raw => growingStacks (Prctl.execute (Prctl.Arguments.decode raw))),
   (Getrandom.number, Handler.returning fun raw => growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))),
   (Sysinfo.number, Handler.returning fun raw => growingStacks (Sysinfo.execute (Sysinfo.Arguments.decode raw))),
   (Prlimit64.number, Handler.returning fun raw => growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))),
   (Getrlimit.number, Handler.returning fun raw => growingStacks (Getrlimit.execute (Getrlimit.Arguments.decode raw))),
   (Memory.Brk.number, Handler.returning fun raw => Memory.Brk.execute (Memory.Brk.Arguments.decode raw)),
   (Memory.Mprotect.number, Handler.returning fun raw => Memory.Mprotect.execute (Memory.Mprotect.Arguments.decode raw)),
   (Memory.Mremap.number, fun raw => Memory.Mremap.execute (Memory.Mremap.Arguments.decode raw)),
   (Memory.Madvise.number, Handler.returning fun raw => Memory.Madvise.execute (Memory.Madvise.Arguments.decode raw)),
   (Memory.Msync.number, Handler.returning fun raw => Memory.Msync.execute (Memory.Msync.Arguments.decode raw)),
   (Memory.Mincore.number, Handler.returning fun raw => growingStacks (Memory.Mincore.execute (Memory.Mincore.Arguments.decode raw))),
   (Memory.Mlock.number, Handler.returning fun raw => Memory.Mlock.execute (Memory.Mlock.Arguments.decode raw)),
   (Memory.Munlock.number, Handler.returning fun raw => Memory.Munlock.execute (Memory.Mlock.Arguments.decode raw)),
   (Memory.Mmap.number, Handler.returning fun raw => Memory.Mmap.execute (Memory.Mmap.Arguments.decode raw)),
   (Memory.Munmap.number, Handler.returning fun raw => Memory.Munmap.execute (Memory.Munmap.Arguments.decode raw)),
   (Files.Pread64.number, Handler.returning fun raw => growingStacks (Files.Pread64.execute (Files.Pread64.Arguments.decode raw))),
   (Files.Pwrite64.number, Handler.returning fun raw => growingStacks (Files.Pwrite64.execute (Files.Pwrite64.Arguments.decode raw))),
   (Files.Lseek.number, Handler.returning fun raw => Files.Lseek.execute (Files.Lseek.Arguments.decode raw)),
   (Files.Dup.number, Handler.returning fun raw => Files.Dup.execute (Files.Dup.Arguments.decode raw)),
   (Files.Dup2.number, Handler.returning fun raw => Files.Dup2.execute (Files.Dup2.Arguments.decode raw)),
   (Files.Dup3.number, Handler.returning fun raw => Files.Dup3.execute (Files.Dup3.Arguments.decode raw)),
   (Files.Getcwd.number, Handler.returning fun raw => growingStacks (Files.Getcwd.execute (Files.Getcwd.Arguments.decode raw))),
   (Files.Fdatasync.number, Handler.returning fun raw => Files.Fdatasync.execute (Files.Fdatasync.Arguments.decode raw)),
   (Files.Fsync.number, Handler.returning fun raw => Files.Fsync.execute (Files.Fsync.Arguments.decode raw)),
   (Files.Fadvise64.number, Handler.returning fun raw => Files.Fadvise64.execute (Files.Fadvise64.Arguments.decode raw)),
   (Files.Fcntl.number, Handler.returning fun raw => Files.Fcntl.execute (Files.Fcntl.Arguments.decode raw)),
   (Files.Poll.number, fun raw => growingStacks (Files.Poll.execute (Files.Poll.Arguments.decode raw))),
   (Files.Ftruncate.number, Handler.returning fun raw => Files.Ftruncate.execute (Files.Ftruncate.Arguments.decode raw)),
   (Files.Fchmod.number, Handler.returning fun raw => Files.Fchmod.execute (Files.Fchmod.Arguments.decode raw)),
   (Files.Fchown.number, Handler.returning fun raw => Files.Fchown.execute (Files.Fchown.Arguments.decode raw)),
   (Files.Utimensat.number, Handler.returning fun raw => growingStacks (Files.Utimensat.execute (Files.Utimensat.Arguments.decode raw))),
   (Files.Fallocate.number, Handler.returning fun raw => Files.Fallocate.execute (Files.Fallocate.Arguments.decode raw)),
   (Files.MemfdCreate.number, Handler.returning fun raw => growingStacks (Files.MemfdCreate.execute (Files.MemfdCreate.Arguments.decode raw))),
   (Getpid.number, Handler.returning fun _ => Getpid.execute),
   (Gettid.number, Handler.returning fun _ => Gettid.execute),
   (Tkill.number, fun raw => Tkill.execute (Tkill.Arguments.decode raw)),
   (Tgkill.number, fun raw => Tgkill.execute (Tgkill.Arguments.decode raw)),
   (Kill.number, Kill.execute),
   (Getppid.number, Handler.returning fun _ => Getppid.execute),
   (Setresid.uidNumber, Handler.returning fun raw => Setresid.execute .user raw),
   (Setresid.gidNumber, Handler.returning fun raw => Setresid.execute .group raw),
   (Getuid.number, Handler.returning fun _ => Getuid.execute),
   (Geteuid.number, Handler.returning fun _ => Geteuid.execute),
   (Getgid.number, Handler.returning fun _ => Getgid.execute),
   (Getegid.number, Handler.returning fun _ => Getegid.execute),
   (Umask.number, Handler.returning fun raw => Umask.execute (raw.arg1.setWidth 32)),
   (SetRobustList.number, Handler.returning fun raw => SetRobustList.execute raw.arg1 raw.arg2),
   (Exit.number, fun raw => growingStacks (Exit.execute (raw.arg1.setWidth 32))),
   (Wait4.number, fun raw => growingStacks (Wait4.execute raw)),
   (ExitGroup.number, fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))),
   (SetTidAddress.number, Handler.returning fun raw => SetTidAddress.execute raw.arg1),
   (ArchPrctl.number, Handler.returning fun raw => growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)),
   (Seccomp.number, Handler.returning fun raw => growingStacks (Seccomp.execute (Seccomp.Arguments.decode raw))),
   (Eventfd.number, Handler.returning fun raw => Eventfd.create (raw.arg1.setWidth 32) 0),
   (Eventfd.eventfd2Number, Handler.returning fun raw =>
     Eventfd.create (raw.arg1.setWidth 32) (raw.arg2.setWidth 32)),
   (Timerfd.createNumber, Handler.returning fun raw =>
     Timerfd.create (raw.arg1.setWidth 32) (raw.arg2.setWidth 32)),
   (Timerfd.settimeNumber, Handler.returning fun raw => growingStacks
     (Timerfd.settime (raw.arg1.setWidth 32) (raw.arg2.setWidth 32) raw.arg3 raw.arg4)),
   (Pipe.number, Handler.returning fun raw => growingStacks (Pipe.create raw.arg1 0)),
   (Pipe.pipe2Number, Handler.returning fun raw =>
     growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))),
   (Socket.Create.number, Handler.returning fun raw =>
     Socket.Create.execute (Socket.Create.Arguments.decode raw)),
   (Socket.Connect.number, fun raw => growingStacks (Socket.Connect.execute (Socket.Connect.Arguments.decode raw))),
   (Socket.Transfer.sendtoNumber, fun raw =>
     growingStacks (Socket.Transfer.sendto (Socket.Transfer.Arguments.decode raw))),
   (Socket.Transfer.recvfromNumber, fun raw =>
     growingStacks (Socket.Transfer.recvfrom (Socket.Transfer.Arguments.decode raw))),
   (Socket.Shutdown.number, Handler.returning fun raw =>
     Socket.Shutdown.execute (Socket.Shutdown.Arguments.decode raw)),
   (Epoll.createNumber, Handler.returning Epoll.create),
   (Epoll.create1Number, Handler.returning Epoll.create1),
   (Epoll.ctlNumber, Handler.returning fun raw => growingStacks (Epoll.ctl raw)),
   (Epoll.waitNumber, fun raw => growingStacks (Epoll.wait raw)),
   (Epoll.pwaitNumber, fun raw => growingStacks (Epoll.pwait raw)),
   (Ioctl.number, fun raw => growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw)))]

def withDriverReleaseOnReturn (body : SysM Outcome) : SysM Outcome := do
  let outcome ← body
  if outcome matches .returns _ then Driver.releaseUnheld (← getCurrentTask).space
  return outcome

def withDriverReleaseOnCompletion (tid : Tid) (step : SysM (BitVec 64)) : SysM (BitVec 64) := do
  let some task := (← get).kernel.task? tid | throw (.input .invalid)
  let value ← step
  if !((← get).kernel.task? tid).any (·.phase matches .blocked _ _) then
    Driver.releaseUnheld task.space
  return value

def execute (kernel : KernelData) (number : BitVec 64) (arguments : RawArguments)
    (answers : List Answer) (cpu : CpuInfo := {}) : Except Stop Result :=
  match catalog.lookup number with
  | none => .error .unsupported
  | some body => runOutcome kernel answers (withDriverReleaseOnReturn (body arguments)) cpu

def advanceExit (work : Task.ExitWork) : SysM Outcome := growingStacks (Exit.advance work)

def finishExec : SysM Outcome := growingStacks do
  let some work := (← get).kernel.pendingExecs.get? (← getCurrent)
    | throw (.invariant "a task finishing an exec has no pending exec")
  Execve.complete work

def waitOperations (tid : Tid) (task : Task) (entry : SyscallEntry) : Wait → WaitOperations
  | .futex wait =>
    { resume := .inPlace (Futex.resume tid task entry wait)
      interrupt := some (return .returns (Futex.interrupt wait).result)
      refusesBlockedWhileSignalPending := false }
  | .eventfdRead file buffer =>
    { resume := .asCurrent (Eventfd.resumeRead file buffer)
      interrupt := some (Eventfd.interrupt file (·.counter == 0))
      refusesBlockedWhileSignalPending := true }
  | .eventfdWrite file value =>
    { resume := .asCurrent (Eventfd.resumeWrite file value)
      interrupt := some (Eventfd.interrupt file (!·.canWrite value))
      refusesBlockedWhileSignalPending := true }
  | .timerfdRead file buffer =>
    { resume := .asCurrent (Timerfd.resumeRead file buffer)
      interrupt := some (Timerfd.interrupt file)
      refusesBlockedWhileSignalPending := true }
  | .pipeRead file buffer count =>
    { resume := .asCurrent (Pipe.resumeRead file [⟨buffer.toNat, count⟩] count)
      interrupt := some (Pipe.interruptRead file)
      refusesBlockedWhileSignalPending := true }
  | .pipeWrite file buffer count written =>
    { resume := .asCurrent (Pipe.resumeWrite file [⟨buffer.toNat, count⟩] count written)
      interrupt := some (Pipe.interruptWrite file written)
      refusesBlockedWhileSignalPending := true }
  | .pipeReadv file buffers count =>
    { resume := .asCurrent (Pipe.resumeRead file buffers count)
      interrupt := some (Pipe.interruptRead file)
      refusesBlockedWhileSignalPending := true }
  | .pipeWritev file buffers count written =>
    { resume := .asCurrent (Pipe.resumeWrite file buffers count written)
      interrupt := some (Pipe.interruptWrite file written)
      refusesBlockedWhileSignalPending := true }
  | .socket (.vsock (.connect file)) =>
    { resume := .asCurrent (Socket.Vsock.resumeConnect file false)
      interrupt := some (Socket.Vsock.resumeConnect file true)
      refusesBlockedWhileSignalPending := true }
  | .socket (.vsock (.send transfer)) =>
    { resume := .asCurrent (Socket.Vsock.resumeTransfer transfer true false)
      interrupt := some (Socket.Vsock.resumeTransfer transfer true true)
      refusesBlockedWhileSignalPending := true }
  | .socket (.vsock (.receive transfer)) =>
    { resume := .asCurrent (Socket.Vsock.resumeTransfer transfer false false)
      interrupt := some (Socket.Vsock.resumeTransfer transfer false true)
      refusesBlockedWhileSignalPending := true }
  | .poll wait =>
    { resume := .asCurrent (Files.Poll.resume wait)
      interrupt := some (Files.Poll.interrupt wait)
      refusesBlockedWhileSignalPending := false }
  | .epoll wait =>
    { resume := .asCurrent (Epoll.resume wait)
      interrupt := some (Epoll.interrupt wait)
      refusesBlockedWhileSignalPending := false }
  | .child target status usage =>
    { resume := .asCurrent (Wait4.resume target status usage)
      interrupt := some (return .returns Errno.ERESTARTSYS.result)
      refusesBlockedWhileSignalPending := true }
  | .pause =>
    { resume := .signalOnly (return .returns Errno.ERESTARTNOHAND.result)
      interrupt := none
      refusesBlockedWhileSignalPending := false }
  | .sleep sleep =>
    { resume := .asCurrent (Time.Nanosleep.resume sleep)
      interrupt := some (Time.Nanosleep.interrupt sleep)
      refusesBlockedWhileSignalPending := false }
  | .mremap address oldLength newLength flags newAddress =>
    { resume := .asCurrent (Memory.Mremap.resume ⟨address, oldLength, newLength, flags, newAddress⟩)
      interrupt := none
      refusesBlockedWhileSignalPending := false }
  | .driver wait => wait.operations tid task entry

def resumeStep (tid : Tid) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let some task := kernel.task? tid | throw (.input .invalid)
  let .blocked entry wait := task.phase | throw (.input .invalid)
  if kernel.current == some tid then throw (.invariant "a blocked task is current")
  let operations := waitOperations tid task entry wait
  let answeredInterrupt : SysM (Option (SysM Outcome)) := do
    let some body := operations.interrupt | return none
    if !(← readIfNext .interrupt) then return none
    return some body
  let (body, interrupts) ← match operations.resume with
    | .signalOnly body => pure (body, true)
    | .asCurrent step =>
      match ← answeredInterrupt with
      | some body => pure (body, true)
      | none => pure (step, false)
    | .inPlace step =>
      match ← answeredInterrupt with
      | some body => pure (body, true)
      | none => return ← step
  if interrupts && !task.signalPending then throw (.input .invalid)
  setKernel ({ kernel with current := some tid }.setTask tid { task with phase := .syscall entry })
  let outcome ← body
  match outcome with
  | .returns value =>
    let phase := match Errno.restartCode? value with
      | some code => .interrupted entry code
      | none => .parked (entry.complete value)
    if (phase matches .interrupted _ _) && !task.signalPending then
      throw (.invariant "a resumed call returns a restart code with no signal pending")
    let saves := value == Errno.ERESTART_RESTARTBLOCK.result
    modifyCurrentTask fun task => { task with
      phase, restartBlock := if saves then some wait.restartBlock else task.restartBlock }
  | .blocked =>
    let .blocked _ _ := (← getCurrentTask).phase
      | throw (.invariant "a resumed call blocks but its task is not blocked")
    if task.signalPending && operations.refusesBlockedWhileSignalPending then
      throw (.input .invalid)
  | .exits =>
    unless wait matches .pipeWrite .. | .pipeWritev .. | .socket (.vsock (.send _)) do
      throw (.invariant "a resumed call exits outside a pipe write or stream send")
    if ((← get).kernel.task? tid).any (·.exitWork.isNone) then
      throw (.invariant "a resumed call exits without exitWork")
  | .restores .. | .executes .. =>
    throw (.invariant "a resumed call ends other than by returning or blocking")
  let current := (← get).kernel
  let selected := if outcome matches .exits then
    kernel.current.filter fun old => (current.task? old).any (·.exitWork.isNone)
  else kernel.current
  let current : KernelData := { current with current := selected }
  match (wait.releaseOrder current.openFileHeld).foldlM
      (fun current file => current.releaseOpenFileChecked file) current with
  | .ok released => setReleased released
  | .error reason => throw (.gap reason)
  return 0

def resume (tid : Tid) : SysM (BitVec 64) :=
  growingStacks (withDriverReleaseOnCompletion tid (resumeStep tid))

def trigger (file : OpenFileId) : SysM (BitVec 64) := do
  let some opened := (← get).kernel.openFiles.openFiles.get? file | throw (.input .invalid)
  match opened.target.testTimerfd with
  | .is state => Timerfd.expire file state
  | .isNot | .unknown => throw (.input .invalid)

def network (socket : SocketId) (event : LinuxUser.Socket.NetworkEvent) : SysM (BitVec 64) :=
  Socket.Network.deliver socket event

def externalPipeEnd (id : PipeId) : SysM (BitVec 64) :=
  Pipe.deliverExternal id

end LinuxUser.Syscalls
