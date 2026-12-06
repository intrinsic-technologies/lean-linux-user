import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Transfer
import LinuxUser.FileSystem.StorageError

namespace LinuxUser.Syscalls.Files.Ftruncate

variable {table : FileTable}

def number : BitVec 64 := 77

structure Arguments where
  descriptor : BitVec 32
  length : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  length := raw.arg2

structure Context where
  file : FileId
  metadata : FileMetadata
  fileSystem : FileSystemImplementation
  size : Option Nat
  length : Nat
  credentials : Credentials

def sizeSealRefuses (seals : FileSeals) (size length : Nat) : Bool :=
  length < size && seals.holdsAny FileSeals.F_SEAL_SHRINK ||
    size < length && seals.holdsAny FileSeals.F_SEAL_GROW

namespace Context

def refusesImmutable (context : Context) : Bool :=
  context.fileSystem.refusesImmutable && context.metadata.immutable

def mayGrow (context : Context) : Bool := context.size.all (· < context.length)

def mayKeepOrShrink (context : Context) : Bool := context.size.all (context.length ≤ ·)

def removesPrivileges (context : Context) : Bool :=
  context.metadata.removesPrivileges context.credentials

end Context

private def failurePointAnswers : TruncateFailurePoint → List Answer
  | .unchanged => [.flag false, .flag false]
  | .sizeChanged => [.flag true, .flag false]
  | .completed => [.flag true, .flag true]

def readFailurePoint : SysM TruncateFailurePoint := do
  match ← readAnswer, ← readAnswer with
  | .flag false, .flag false => return .unchanged
  | .flag true, .flag false => return .sizeChanged
  | .flag true, .flag true => return .completed
  | _, _ => throw (.input .invalid)

inductive Failure where
  | fileTooLarge
  | textFileBusy
  | storage (error : StorageError) (state : TruncateFailurePoint)
  deriving DecidableEq

namespace Failure

def toErrno : Failure → Errno
  | .fileTooLarge => .EFBIG
  | .textFileBusy => .ETXTBSY
  | .storage error _ => error.toErrno

def toAnswers : Failure → List Answer
  | .fileTooLarge => [.error Errno.EFBIG]
  | .textFileBusy => [.error Errno.ETXTBSY]
  | .storage error state => .error error.toErrno :: failurePointAnswers state

def read (error : Errno) : SysM Failure := do
  if error == Errno.EFBIG then return .fileTooLarge
  else if error == Errno.ETXTBSY then return .textFileBusy
  else
    let some storageError := StorageError.ofErrno? error | throw (.input .invalid)
    let state ← readFailurePoint
    return .storage storageError state

def allowedFor (context : Context) : Failure → Bool
  | .fileTooLarge =>
    context.fileSystem.truncateBusyOrTooLarge && !context.metadata.immutable &&
      context.mayGrow
  | .textFileBusy =>
    context.fileSystem.truncateBusyOrTooLarge && !context.metadata.immutable &&
      context.mayKeepOrShrink
  | .storage error state =>
    context.fileSystem.truncateFailureAllowed {
      immutable := context.metadata.immutable, mayGrow := context.mayGrow
      hasAcl := context.metadata.hasAcl, removesSetId := context.removesPrivileges }
      error state

def kernelAfterFailure (kernel : KernelData) (context : Context) : Failure → KernelData
  | .storage _ .sizeChanged => kernel.truncateFileContents context.file context.length
  | .storage _ .completed => kernel.truncateFile context.file context.length context.credentials
  | .storage _ .unchanged | .fileTooLarge | .textFileBusy => kernel

def readAtFileSizeLimit (context : Context) : SysM (BitVec 64) := do
  match ← peekError? with
  | some error =>
    if error == Errno.EAGAIN then return ← failAtFileSizeLimit
    let _ ← readAnswer
    let some storageError := StorageError.ofErrno? error | throw (.input .invalid)
    let facts : TruncateFacts := {
      immutable := true, mayGrow := true, hasAcl := context.metadata.hasAcl
      removesSetId := context.removesPrivileges }
    let point ← readFailurePoint
    unless point == .unchanged &&
        context.fileSystem.truncateFailureAllowed facts storageError .unchanged do
      throw (.input .invalid)
    return error.result
  | _ => failAtFileSizeLimit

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
    if context.refusesImmutable then .returning Errno.EPERM.result kernel
    else .returning 0 (kernel.truncateFile context.file context.length context.credentials)
  | .failed failure _ => .returning failure.toErrno.result (failure.kernelAfterFailure kernel context)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  if arguments.length.toInt < 0 then return Errno.EINVAL.result
  let length := arguments.length.toNat
  let kernel := (← get).kernel
  let table ← getFileTable
  let some descriptor ← descriptorContext? kernel table arguments.descriptor.toNat
    | return Errno.EBADF.result
  if descriptor.openFile.hasFlag OpenFlags.O_PATH then return Errno.EBADF.result
  match descriptor.openFile.target.inodeKind with
  | none => throw (.gap "unsupported ftruncate target")
  | some .characterDevice | some .anonymous | some .fifo | some .socket => return Errno.EINVAL.result
  | some .file =>
    let some file := fileContext? kernel descriptor
      | throw (.gap "ftruncate file metadata is unknown")
    gapOnDeviceNodeOrDevtmpfsFile "ftruncate" file.metadata
    unless file.metadata.kind == .regular && (OpenFile.writable? file.openFile).isSome do
      return Errno.EINVAL.result
    if !file.openFile.hasFlag OpenFlags.O_LARGEFILE && maxNonLfs < length then
      return Errno.EINVAL.result
    if file.metadata.appendOnly then return Errno.EPERM.result
    let fileSystem ← match checkedImplementation "ftruncate" file.metadata with
      | .error reason => throw (.gap reason)
      | .ok fileSystem => pure fileSystem
    kernel.hostFacts.fileIdentitiesMapped.requireHolds (.fileIdentities "ftruncate")
    let contents := kernel.fileSystem.contents.get? file.file
    let size := contents.bind FileContents.size?
    if size.isNone && file.metadata.seals.holdsAny (FileSeals.F_SEAL_SHRINK ||| FileSeals.F_SEAL_GROW) then
      throw (.gap "ftruncate of a file with size seals whose size is unknown")
    if !(contents matches some (.known ..)) && 0 < length && kernel.fileMapped file.file then
      throw (.gap "ftruncate of a mapped file whose contents are unknown")
    let context : Context := {
      file := file.file, metadata := file.metadata, fileSystem, size, length
      credentials := (← getCurrentTask).credentials }
    if !context.refusesImmutable && context.mayGrow then
      let limit ← resourceLimit RLIMIT_FSIZE
      if limit.soft != -1 && limit.soft.toNat < length then
        if size.isNone then
          throw (.gap "ftruncate past RLIMIT_FSIZE of a file whose size is unknown")
        return ← Failure.readAtFileSizeLimit context
    if size.any (sizeSealRefuses file.metadata.seals · length) then return Errno.EPERM.result
    applyEffect (effect kernel context (← Choice.read context))

end LinuxUser.Syscalls.Files.Ftruncate
