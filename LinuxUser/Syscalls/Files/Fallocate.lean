import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.FileSystem.StorageError
import LinuxUser.Syscalls.Files.Transfer

namespace LinuxUser.Syscalls.Files.Fallocate

variable {table : FileTable}

def number : BitVec 64 := 285

def FALLOC_FL_KEEP_SIZE : BitVec 32 := 0x01
def FALLOC_FL_PUNCH_HOLE : BitVec 32 := 0x02
def FALLOC_FL_COLLAPSE_RANGE : BitVec 32 := 0x08
def FALLOC_FL_ZERO_RANGE : BitVec 32 := 0x10
def FALLOC_FL_INSERT_RANGE : BitVec 32 := 0x20
def FALLOC_FL_UNSHARE_RANGE : BitVec 32 := 0x40
def FALLOC_FL_WRITE_ZEROES : BitVec 32 := 0x80

def modeMask : BitVec 32 :=
  FALLOC_FL_PUNCH_HOLE ||| FALLOC_FL_COLLAPSE_RANGE ||| FALLOC_FL_ZERO_RANGE |||
    FALLOC_FL_INSERT_RANGE ||| FALLOC_FL_UNSHARE_RANGE ||| FALLOC_FL_WRITE_ZEROES

structure Arguments where
  descriptor : BitVec 32
  mode : BitVec 32
  offset : BitVec 64
  length : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  mode := raw.arg2.setWidth 32
  offset := raw.arg3
  length := raw.arg4

def modeValid (mode : BitVec 32) : Bool :=
  if mode &&& ~~~(modeMask ||| FALLOC_FL_KEEP_SIZE) != 0 then false else
  let keep := mode &&& FALLOC_FL_KEEP_SIZE != 0
  let selected := mode &&& modeMask
  if selected == 0 || selected == FALLOC_FL_UNSHARE_RANGE || selected == FALLOC_FL_ZERO_RANGE then true
  else if selected == FALLOC_FL_PUNCH_HOLE then keep
  else if selected == FALLOC_FL_COLLAPSE_RANGE || selected == FALLOC_FL_INSERT_RANGE ||
      selected == FALLOC_FL_WRITE_ZEROES then !keep
  else false

def punchesHole (mode : BitVec 32) : Bool :=
  mode == FALLOC_FL_PUNCH_HOLE ||| FALLOC_FL_KEEP_SIZE

def lateError (kind : FileKind) (offset length : Nat) : Option Errno :=
  match kind with
  | .directory => some Errno.EISDIR
  | .symbolicLink _ => some Errno.ENODEV
  | .regular => if maxFileOffset < offset + length then some Errno.EFBIG else none
  | .device _ => some Errno.ENODEV

def punchRefusal (metadata : FileMetadata) (offset length : Nat) : Option Errno :=
  if metadata.appendOnly || metadata.immutable then some Errno.EPERM
  else match lateError metadata.kind offset length with
    | some error => some error
    | none => if metadata.seals.writeSealed then some Errno.EPERM else none

structure Context where
  file : FileId
  metadata : FileMetadata
  fileSystem : FileSystemImplementation
  offset : Nat
  length : Nat
  credentials : Credentials
  lateError : Option Errno

def Context.removesPrivileges (context : Context) : Bool :=
  context.metadata.removesPrivileges context.credentials

inductive Failure where
  | textFileBusy
  | fileTooLarge
  | storage (error : StorageError) (privilegesRemoved : Bool)
  deriving DecidableEq

namespace Failure

def toErrno : Failure → Errno
  | .textFileBusy => .ETXTBSY
  | .fileTooLarge => .EFBIG
  | .storage error _ => error.toErrno

def toAnswers : Failure → List Answer
  | .textFileBusy => [.error Errno.ETXTBSY]
  | .fileTooLarge => [.error Errno.EFBIG]
  | .storage error privilegesRemoved => [.error error.toErrno, .flag privilegesRemoved]

def read (error : Errno) : SysM Failure := do
  if error == Errno.ETXTBSY then return .textFileBusy
  else if error == Errno.EFBIG then return .fileTooLarge
  else
    let some storageError := StorageError.ofErrno? error | throw (.input .invalid)
    match ← readAnswer with
    | .flag privilegesRemoved => return .storage storageError privilegesRemoved
    | _ => throw (.input .invalid)

def allowedFor (context : Context) : Failure → Bool
  | .textFileBusy => context.fileSystem.allocateCallbackFails
  | .fileTooLarge => context.fileSystem.allocateCallbackFails && context.lateError.isNone
  | .storage error privilegesRemoved =>
    context.fileSystem.allocateCallbackFails && context.lateError.isNone &&
      (!privilegesRemoved || !error.allocates || context.removesPrivileges)

def kernelAfterFailure (kernel : KernelData) (context : Context) : Failure → KernelData
  | .storage _ true => kernel.removeFilePrivileges context.file context.credentials
  | .storage _ false | .textFileBusy | .fileTooLarge => kernel

end Failure

inductive Choice (context : Context) where
  | completes
  | failed (failure : Failure) (allowed : failure.allowedFor context = true)

namespace Choice

def toAnswers {context : Context} : Choice context → List Answer
  | .completes => []
  | .failed failure _ => failure.toAnswers

def read (context : Context) : SysM (Choice context) := do
  match ← peekAnswer? with
  | none => return .completes
  | some _ =>
    match ← readAnswer with
    | .error error =>
      let failure ← Failure.read error
      if allowed : failure.allowedFor context = true then return .failed failure allowed
      else throw (.input .invalid)
    | _ => throw (.input .invalid)

end Choice

def effect (kernel : KernelData) (context : Context) : Choice context → Effect
  | .completes =>
    match context.lateError with
    | some error => .returning error.result kernel
    | none =>
      let kernel := kernel.zeroFileRange context.file context.offset context.length
      .returning 0 (kernel.removeFilePrivileges context.file context.credentials)
  | .failed failure _ => .returning failure.toErrno.result (failure.kernelAfterFailure kernel context)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let some descriptor ← descriptorContext? kernel table arguments.descriptor.toNat
    | return Errno.EBADF.result
  if descriptor.openFile.hasFlag OpenFlags.O_PATH then return Errno.EBADF.result
  if arguments.offset.toInt < 0 || arguments.length.toInt ≤ 0 then return Errno.EINVAL.result
  let offset := arguments.offset.toNat
  let length := arguments.length.toNat
  unless modeValid arguments.mode do return Errno.EOPNOTSUPP.result
  unless (OpenFile.writable? descriptor.openFile).isSome do return Errno.EBADF.result
  match descriptor.openFile.target.inodeKind with
  | none => throw (.gap "unsupported fallocate target")
  | some .characterDevice =>
    throw (.gap "fallocate of a character device, whose inode flags are unknown")
  | some .anonymous | some .socket => return Errno.ENODEV.result
  | some .fifo => return Errno.ESPIPE.result
  | some .file =>
    let some file := fileContext? kernel descriptor
      | throw (.gap "fallocate file metadata is unknown")
    gapOnDeviceNodeOrDevtmpfsFile "fallocate" file.metadata
    if arguments.mode &&& ~~~FALLOC_FL_KEEP_SIZE != 0 && file.metadata.appendOnly then
      return Errno.EPERM.result
    if file.metadata.immutable then return Errno.EPERM.result
    let lateError := lateError file.metadata.kind offset length
    unless file.metadata.kind == .regular do
      return (lateError.getD Errno.ENODEV).result
    let fileSystem ← match checkedImplementation "fallocate" file.metadata with
      | .error reason => throw (.gap reason)
      | .ok fileSystem => pure fileSystem
    if lateError.isNone then
      unless punchesHole arguments.mode do
        throw (.gap "fallocate mode other than punching a hole is outside the model")
      kernel.hostFacts.fileIdentitiesMapped.requireHolds (.fileIdentities "fallocate")
      if file.metadata.seals.writeSealed then return Errno.EPERM.result
    let context : Context := {
      file := file.file, metadata := file.metadata, fileSystem, offset, length, lateError
      credentials := (← getCurrentTask).credentials }
    applyEffect (effect kernel context (← Choice.read context))

end LinuxUser.Syscalls.Files.Fallocate
