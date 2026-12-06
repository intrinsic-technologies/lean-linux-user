import LinuxUser.Seccomp.Bpf
import LinuxUser.Syscalls.Errno

namespace LinuxUser.Seccomp

def SECCOMP_SET_MODE_STRICT : Nat := 0
def SECCOMP_SET_MODE_FILTER : Nat := 1
def SECCOMP_GET_ACTION_AVAIL : Nat := 2
def SECCOMP_GET_NOTIF_SIZES : Nat := 3

def SECCOMP_MODE_STRICT : Nat := 1
def SECCOMP_MODE_FILTER : Nat := 2

def SECCOMP_FILTER_FLAG_TSYNC : Nat := 1
def SECCOMP_FILTER_FLAG_LOG : Nat := 2
def SECCOMP_FILTER_FLAG_SPEC_ALLOW : Nat := 4
def SECCOMP_FILTER_FLAG_NEW_LISTENER : Nat := 8
def SECCOMP_FILTER_FLAG_TSYNC_ESRCH : Nat := 16
def SECCOMP_FILTER_FLAG_WAIT_KILLABLE_RECV : Nat := 32
def SECCOMP_FILTER_FLAG_MASK : Nat := 0x3f

def SECCOMP_RET_KILL_PROCESS : UInt32 := 0x8000_0000
def SECCOMP_RET_KILL_THREAD : UInt32 := 0
def SECCOMP_RET_TRAP : UInt32 := 0x0003_0000
def SECCOMP_RET_ERRNO : UInt32 := 0x0005_0000
def SECCOMP_RET_USER_NOTIF : UInt32 := 0x7fc0_0000
def SECCOMP_RET_TRACE : UInt32 := 0x7ff0_0000
def SECCOMP_RET_LOG : UInt32 := 0x7ffc_0000
def SECCOMP_RET_ALLOW : UInt32 := 0x7fff_0000
def SECCOMP_RET_ACTION_FULL : UInt32 := 0xffff_0000
def SECCOMP_RET_DATA : UInt32 := 0xffff

def AUDIT_ARCH_X86_64 : UInt32 := 0xc000_003e

def MAX_INSNS_PER_PATH : Nat := 32768

def data (nr : UInt32) (ip : UInt64) (args : List UInt64) : Bpf.Data :=
  let first := nr.toUInt64 ||| AUDIT_ARCH_X86_64.toUInt64 <<< 32
  let fields := first :: ip :: args
  Vector.ofFn fun word =>
    let field := fields.getD (word.val / 2) 0
    (if word.val % 2 == 0 then field else field >>> 32).toUInt32

def actionOnly (ret : UInt32) : Int :=
  (ret &&& SECCOMP_RET_ACTION_FULL).toInt32.toInt

def runFilters (filters : List Bpf.Filter) (seccompData : Bpf.Data) : UInt32 :=
  filters.foldl (init := SECCOMP_RET_ALLOW) fun ret filter =>
    let current := filter.run seccompData
    if actionOnly current < actionOnly ret then current else ret

inductive Verdict where
  | allow
  | returns (value : BitVec 64)
  | trap (data : Nat)
  | killProcess
  | killThread
  deriving DecidableEq

def uretprobeNumber : BitVec 64 := 335
def uprobeNumber : BitVec 64 := 336

def check (filters : List Bpf.Filter) (nr ip : BitVec 64) (args : List (BitVec 64))
    (onlyLiveThread : Bool) : Verdict :=
  match filters with
  | [] => .allow
  | _ :: _ =>
    if nr == uretprobeNumber || nr == uprobeNumber then .allow else
    let seccompData := data (UInt32.ofNat nr.toNat) (UInt64.ofNat ip.toNat)
      (args.map fun arg => UInt64.ofNat arg.toNat)
    let ret := runFilters filters seccompData
    let value := (ret &&& SECCOMP_RET_DATA).toNat
    let action := ret &&& SECCOMP_RET_ACTION_FULL
    if action == SECCOMP_RET_ALLOW || action == SECCOMP_RET_LOG then .allow
    else if action == SECCOMP_RET_ERRNO then
      .returns (BitVec.ofInt 64 (-Int.ofNat (min value Syscalls.Errno.MAX_ERRNO)))
    else if action == SECCOMP_RET_TRACE || action == SECCOMP_RET_USER_NOTIF then
      .returns Syscalls.Errno.ENOSYS.result
    else if action == SECCOMP_RET_KILL_THREAD && !onlyLiveThread then .killThread
    else if action == SECCOMP_RET_TRAP then .trap value
    else .killProcess

end LinuxUser.Seccomp
