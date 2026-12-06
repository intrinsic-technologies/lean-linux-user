import Std

namespace LinuxUser.Syscalls

abbrev Errno := { value : Nat // 0 < value ∧ value ≤ 4095 }

def Errno.MAX_ERRNO : Nat := 4095

def Errno.result (error : Errno) : BitVec 64 :=
  BitVec.ofInt 64 (-Int.ofNat error.val)

def Errno.EPERM : Errno := ⟨1, by omega⟩
def Errno.ENOENT : Errno := ⟨2, by omega⟩
def Errno.ESRCH : Errno := ⟨3, by omega⟩
def Errno.EINTR : Errno := ⟨4, by omega⟩
def Errno.EIO : Errno := ⟨5, by omega⟩
def Errno.ENXIO : Errno := ⟨6, by omega⟩
def Errno.E2BIG : Errno := ⟨7, by omega⟩
def Errno.ENOEXEC : Errno := ⟨8, by omega⟩
def Errno.EBADF : Errno := ⟨9, by omega⟩
def Errno.ECHILD : Errno := ⟨10, by omega⟩
def Errno.EAGAIN : Errno := ⟨11, by omega⟩
def Errno.ENOMEM : Errno := ⟨12, by omega⟩
def Errno.EACCES : Errno := ⟨13, by omega⟩
def Errno.EFAULT : Errno := ⟨14, by omega⟩
def Errno.EBUSY : Errno := ⟨16, by omega⟩
def Errno.EEXIST : Errno := ⟨17, by omega⟩
def Errno.ENODEV : Errno := ⟨19, by omega⟩
def Errno.ENOTDIR : Errno := ⟨20, by omega⟩
def Errno.EISDIR : Errno := ⟨21, by omega⟩
def Errno.EINVAL : Errno := ⟨22, by omega⟩
def Errno.ENFILE : Errno := ⟨23, by omega⟩
def Errno.EMFILE : Errno := ⟨24, by omega⟩
def Errno.ENOTTY : Errno := ⟨25, by omega⟩
def Errno.ETXTBSY : Errno := ⟨26, by omega⟩
def Errno.EFBIG : Errno := ⟨27, by omega⟩
def Errno.ENOSPC : Errno := ⟨28, by omega⟩
def Errno.ESPIPE : Errno := ⟨29, by omega⟩
def Errno.EROFS : Errno := ⟨30, by omega⟩
def Errno.EPIPE : Errno := ⟨32, by omega⟩
def Errno.ERANGE : Errno := ⟨34, by omega⟩
def Errno.ENAMETOOLONG : Errno := ⟨36, by omega⟩
def Errno.ENOSYS : Errno := ⟨38, by omega⟩
def Errno.EBADE : Errno := ⟨52, by omega⟩
def Errno.ENODATA : Errno := ⟨61, by omega⟩
def Errno.ETIME : Errno := ⟨62, by omega⟩
def Errno.ENOLINK : Errno := ⟨67, by omega⟩
def Errno.EREMCHG : Errno := ⟨78, by omega⟩
def Errno.ELIBBAD : Errno := ⟨80, by omega⟩
def Errno.EILSEQ : Errno := ⟨84, by omega⟩
def Errno.ETOOMANYREFS : Errno := ⟨109, by omega⟩
def Errno.ETIMEDOUT : Errno := ⟨110, by omega⟩
def Errno.ENOTSOCK : Errno := ⟨88, by omega⟩
def Errno.EDESTADDRREQ : Errno := ⟨89, by omega⟩
def Errno.EPROTO : Errno := ⟨71, by omega⟩
def Errno.EPROTONOSUPPORT : Errno := ⟨93, by omega⟩
def Errno.ESOCKTNOSUPPORT : Errno := ⟨94, by omega⟩
def Errno.EAFNOSUPPORT : Errno := ⟨97, by omega⟩
def Errno.EADDRNOTAVAIL : Errno := ⟨99, by omega⟩
def Errno.ENETUNREACH : Errno := ⟨101, by omega⟩
def Errno.ECONNRESET : Errno := ⟨104, by omega⟩
def Errno.EISCONN : Errno := ⟨106, by omega⟩
def Errno.ENOTCONN : Errno := ⟨107, by omega⟩
def Errno.EALREADY : Errno := ⟨114, by omega⟩
def Errno.EINPROGRESS : Errno := ⟨115, by omega⟩
def Errno.EUCLEAN : Errno := ⟨117, by omega⟩
def Errno.EREMOTEIO : Errno := ⟨121, by omega⟩
def Errno.ELOOP : Errno := ⟨40, by omega⟩
def Errno.EBADMSG : Errno := ⟨74, by omega⟩
def Errno.EOVERFLOW : Errno := ⟨75, by omega⟩
def Errno.EMSGSIZE : Errno := ⟨90, by omega⟩
def Errno.EOPNOTSUPP : Errno := ⟨95, by omega⟩
def Errno.EDQUOT : Errno := ⟨122, by omega⟩
def Errno.ENOTSUPP : Errno := ⟨524, by omega⟩
def Errno.ERESTARTSYS : Errno := ⟨512, by omega⟩
def Errno.ERESTARTNOINTR : Errno := ⟨513, by omega⟩
def Errno.ERESTARTNOHAND : Errno := ⟨514, by omega⟩
def Errno.ERESTART_RESTARTBLOCK : Errno := ⟨516, by omega⟩

def Errno.restartCodes : List Errno :=
  [.ERESTARTSYS, .ERESTARTNOINTR, .ERESTARTNOHAND, .ERESTART_RESTARTBLOCK]

def Errno.restartCode? (value : BitVec 64) : Option Errno :=
  Errno.restartCodes.find? (·.result == value)

def Errno.notListedYet (_ : Errno) : Bool := true

end LinuxUser.Syscalls
