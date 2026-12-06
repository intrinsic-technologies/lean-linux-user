import Init.Data.BitVec

namespace LinuxUser.Signal

def SIGQUIT : Nat := 3
def SIGILL : Nat := 4
def SIGTRAP : Nat := 5
def SIGABRT : Nat := 6
def SIGBUS : Nat := 7
def SIGFPE : Nat := 8
def SIGKILL : Nat := 9
def SIGSEGV : Nat := 11
def SIGPIPE : Nat := 13
def SIGTERM : Nat := 15
def SIGCHLD : Nat := 17
def SIGCONT : Nat := 18
def SIGSTOP : Nat := 19
def SIGTSTP : Nat := 20
def SIGTTIN : Nat := 21
def SIGTTOU : Nat := 22
def SIGURG : Nat := 23
def SIGXCPU : Nat := 24
def SIGXFSZ : Nat := 25
def SIGWINCH : Nat := 28
def SIGSYS : Nat := 31

def SIGRTMIN : Nat := 32

inductive DefaultAction where
  | ignore
  | stop
  | terminate (core : Bool)
  deriving DecidableEq

def defaultAction (signal : Nat) : DefaultAction :=
  if [SIGCONT, SIGCHLD, SIGWINCH, SIGURG].contains signal then .ignore
  else if [SIGSTOP, SIGTSTP, SIGTTIN, SIGTTOU].contains signal then .stop
  else .terminate ([SIGQUIT, SIGILL, SIGTRAP, SIGABRT, SIGFPE, SIGSEGV, SIGBUS, SIGSYS, SIGXCPU,
    SIGXFSZ].contains signal)

def synchronous (signal : Nat) : Bool :=
  [SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE, SIGSYS].contains signal

def unblockable (signal : Nat) : Bool :=
  signal == SIGKILL || signal == SIGSTOP

def bit (signal : Nat) : BitVec 64 :=
  1 <<< (signal - 1)

def unblockableMask : BitVec 64 :=
  bit SIGKILL ||| bit SIGSTOP

def member (mask : BitVec 64) (signal : Nat) : Bool :=
  mask &&& bit signal != 0

def NSIG : Nat := 64

def maskSize : Nat := 8

def SIG_DFL : BitVec 64 := 0
def SIG_IGN : BitVec 64 := 1

def SA_NOCLDWAIT : BitVec 64 := 2
def SA_SIGINFO : BitVec 64 := 4
def SA_RESTORER : BitVec 64 := 0x04000000
def SA_ONSTACK : BitVec 64 := 0x08000000
def SA_RESTART : BitVec 64 := 0x10000000
def SA_NODEFER : BitVec 64 := 0x40000000
def SA_RESETHAND : BitVec 64 := 0x80000000
def UAPI_SA_FLAGS : BitVec 64 := 0xdc000807

def SS_ONSTACK : BitVec 32 := 1
def SS_DISABLE : BitVec 32 := 2
def SS_AUTODISARM : BitVec 32 := 0x80000000
def MINSIGSTKSZ : BitVec 64 := 2048

def SI_USER : BitVec 32 := 0
def SI_TKILL : BitVec 32 := BitVec.ofInt 32 (-6)

def SI_KERNEL : Nat := 128
def CLD_EXITED : BitVec 32 := 1
def CLD_KILLED : BitVec 32 := 2
def CLD_DUMPED : BitVec 32 := 3

def SYS_SECCOMP : Nat := 1
def ILL_ILLOPN : Nat := 2
def FPE_INTDIV : Nat := 1
def FPE_FLTDIV : Nat := 3
def FPE_FLTOVF : Nat := 4
def FPE_FLTUND : Nat := 5
def FPE_FLTRES : Nat := 6
def FPE_FLTINV : Nat := 7
def SEGV_MAPERR : Nat := 1
def SEGV_ACCERR : Nat := 2
def BUS_ADRALN : Nat := 1
def BUS_ADRERR : Nat := 2

structure Action where
  handler : BitVec 64 := 0
  flags : BitVec 64 := 0
  restorer : BitVec 64 := 0
  mask : BitVec 64 := 0
  deriving DecidableEq, Inhabited

def Action.filtered (action : Action) : Action :=
  { action with
    flags := action.flags &&& UAPI_SA_FLAGS
    mask := action.mask &&& ~~~ unblockableMask }

def Action.ignores (action : Action) (signal : Nat) : Bool :=
  action.handler == SIG_IGN || (action.handler == SIG_DFL && defaultAction signal == .ignore)

structure Info where
  number : Nat
  code : BitVec 32
  address : BitVec 64
  errno : BitVec 32 := 0
  syscall : BitVec 32 := 0
  arch : BitVec 32 := 0
  childStatus : BitVec 32 := 0
  userTicks : BitVec 64 := 0
  systemTicks : BitVec 64 := 0
  deriving DecidableEq, Inhabited

def Info.sent (signal pid uid : Nat) (code : BitVec 32 := SI_TKILL) : Info :=
  { number := signal, code
    address := BitVec.ofNat 64 uid <<< 32 ||| BitVec.ofNat 64 (pid % 2 ^ 32) }

def Info.unqueued (signal : Nat) : Info :=
  { number := signal, code := SI_USER, address := 0 }

structure AltStack where
  address : BitVec 64 := 0
  size : BitVec 64 := 0
  flags : BitVec 32 := SS_DISABLE
  deriving DecidableEq, Inhabited

structure FaultRecord where
  trapNumber : BitVec 64 := 0
  errorCode : BitVec 64 := 0
  cr2 : BitVec 64 := 0
  deriving DecidableEq

def AltStack.contains (stack : AltStack) (sp : BitVec 64) : Bool :=
  stack.address < sp && sp - stack.address ≤ stack.size

def AltStack.onStack (stack : AltStack) (sp : BitVec 64) : Bool :=
  stack.flags &&& SS_AUTODISARM == 0 && stack.contains sp

def AltStack.status (stack : AltStack) (sp : BitVec 64) : BitVec 32 :=
  if stack.size == 0 then SS_DISABLE else if stack.onStack sp then SS_ONSTACK else 0

def AltStack.reported (stack : AltStack) (sp : BitVec 64) : AltStack :=
  { stack with flags := stack.status sp ||| (stack.flags &&& SS_AUTODISARM) }

end LinuxUser.Signal
