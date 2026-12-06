import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.FileOperations

namespace LinuxUser.Syscalls.Files.FileSync

inductive FlushError where
  | notSupported
  | timeout
  | noSpace
  | transport
  | target
  | reservationConflict
  | medium
  | protection
  | deviceResource
  | again
  | offline
  | deviceMapperRequeue
  | openZonesExceeded
  | activeZonesExceeded
  | durationLimit
  | invalid

namespace FlushError

def toErrno : FlushError → Errno
  | .notSupported => .EOPNOTSUPP
  | .timeout => .ETIMEDOUT
  | .noSpace => .ENOSPC
  | .transport => .ENOLINK
  | .target => .EREMOTEIO
  | .reservationConflict => .EBADE
  | .medium => .ENODATA
  | .protection => .EILSEQ
  | .deviceResource => .EBUSY
  | .again => .EAGAIN
  | .offline => .ENODEV
  | .deviceMapperRequeue => .EREMCHG
  | .openZonesExceeded => .ETOOMANYREFS
  | .activeZonesExceeded => .EOVERFLOW
  | .durationLimit => .ETIME
  | .invalid => .EINVAL

def all : List FlushError :=
  [.notSupported, .timeout, .noSpace, .transport, .target, .reservationConflict, .medium,
    .protection, .deviceResource, .again, .offline, .deviceMapperRequeue, .openZonesExceeded,
    .activeZonesExceeded, .durationLimit, .invalid]

def ofErrno? (error : Errno) : Option FlushError :=
  all.find? (·.toErrno == error)

end FlushError

inductive SyncError where
  | io
  | emergencyReadOnly
  | corruption
  | outOfMemory
  | flush (error : FlushError)

namespace SyncError

def toErrno : SyncError → Errno
  | .io => .EIO
  | .emergencyReadOnly => .EROFS
  | .corruption => .EUCLEAN
  | .outOfMemory => .ENOMEM
  | .flush error => error.toErrno

def ofErrno? (error : Errno) : Option SyncError :=
  if error == Errno.EIO then some .io
  else if error == Errno.EROFS then some .emergencyReadOnly
  else if error == Errno.EUCLEAN then some .corruption
  else if error == Errno.ENOMEM then some .outOfMemory
  else (FlushError.ofErrno? error).map .flush

end SyncError

inductive Choice (metadata : FileMetadata) where
  | complete
  | failed (error : SyncError)
    (fails : (implementationOf metadata).any (·.syncErrors) = true)

namespace Choice

def toAnswers {metadata : FileMetadata} : Choice metadata → List Answer
  | .complete => [.value 0]
  | .failed error _ => [.error error.toErrno]

def read (metadata : FileMetadata) : SysM (Choice metadata) := do
  match ← readAnswer with
  | .value 0 => return .complete
  | .error error =>
    let some failure := SyncError.ofErrno? error | throw (.input .invalid)
    if fails : (implementationOf metadata).any (·.syncErrors) = true then
      return .failed failure fails
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

end Choice

def effect {metadata : FileMetadata} (kernel : KernelData) : Choice metadata → Effect
  | .complete => .returning 0 kernel
  | .failed error _ => .returning error.toErrno.result kernel

def checkDescriptor (call : String) (kernel : KernelData) (table : FileTable)
    (descriptor : Nat) : SysM (Except Errno FileMetadata) := do
  let some descriptor ← descriptorContext? kernel table descriptor | return .error Errno.EBADF
  if descriptor.openFile.hasFlag OpenFlags.O_PATH then return .error Errno.EBADF
  FileOperations.fsync call descriptor

end LinuxUser.Syscalls.Files.FileSync
