import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.FileInode
import LinuxUser.Memory.FileMapping

namespace LinuxUser.Syscalls.Files.Fcntl

variable {table : FileTable}

open FileTable

def number : BitVec 64 := 72

structure Arguments where
  descriptor : BitVec 32
  command : BitVec 32
  argument : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  command := raw.arg2.setWidth 32
  argument := raw.arg3.setWidth 32

namespace Arguments

def F_DUPFD : BitVec 32 := 0
def F_GETFD : BitVec 32 := 1
def F_SETFD : BitVec 32 := 2
def F_GETFL : BitVec 32 := 3
def F_SETFL : BitVec 32 := 4
def F_DUPFD_CLOEXEC : BitVec 32 := 1030
def F_ADD_SEALS : BitVec 32 := 1033
def F_GET_SEALS : BitVec 32 := 1034
def FD_CLOEXEC : BitVec 32 := 1

end Arguments

private def settableStatus : BitVec 32 := OpenFlags.O_APPEND ||| OpenFlags.O_NONBLOCK
private def unsupportedStatus : BitVec 32 :=
  OpenFlags.FASYNC ||| OpenFlags.O_DIRECT ||| OpenFlags.O_NOATIME

private def unsupportedChange {kernel : KernelData} (descriptor : DescriptorContext kernel table)
    (requested : BitVec 32) : Bool :=
  (descriptor.openFile.status ^^^ requested) &&& unsupportedStatus != 0

private def pathCommandAllowed (command : BitVec 32) : Bool :=
  command == Arguments.F_DUPFD || command == Arguments.F_DUPFD_CLOEXEC ||
    command == Arguments.F_GETFD || command == Arguments.F_SETFD ||
    command == Arguments.F_GETFL

def setflNotPermitted (kernel : KernelData) (descriptor : DescriptorContext kernel table)
    (requested : BitVec 32) : Bool :=
  FileInode.appendOnly kernel descriptor &&
    (descriptor.openFile.status ^^^ requested) &&& OpenFlags.O_APPEND != 0

private inductive Operation where
  | getfd
  | setfd (closeOnExec : Bool)
  | getfl
  | setfl (requestedStatus : BitVec 32)
  | getSeals (seals : BitVec 32)
  | addSeals (file : FileId) (seals : BitVec 32)

private inductive Validation where
  | fixedFailure (error : Errno)
  | duplicate (minimum limit : Nat) (closeOnExec : Bool)
  | operation (operation : Operation)
  | gap (reason : String)

def allSeals : BitVec 32 := 0x3f

private def addSeals (kernel : KernelData) (descriptor : DescriptorContext kernel table)
    (requested : BitVec 32) : Validation :=
  if (OpenFile.writable? descriptor.openFile).isNone then .fixedFailure Errno.EPERM
  else if requested &&& ~~~allSeals != 0 then .fixedFailure Errno.EINVAL
  else match FileInode.seals kernel descriptor with
    | .error reason => .gap reason
    | .ok none => .fixedFailure Errno.EINVAL
    | .ok (some (file, held, metadata)) =>
      let added := if requested &&& FileSeals.F_SEAL_EXEC != 0 && metadata.mode &&& 0o111 != 0 then
          requested ||| FileSeals.F_SEAL_SHRINK ||| FileSeals.F_SEAL_GROW |||
            FileSeals.F_SEAL_WRITE ||| FileSeals.F_SEAL_FUTURE_WRITE
        else requested
      if held &&& FileSeals.F_SEAL_SEAL != 0 then .fixedFailure Errno.EPERM
      else if added &&& FileSeals.F_SEAL_WRITE != 0 && held &&& FileSeals.F_SEAL_WRITE == 0 &&
          kernel.writablyMapped file then .fixedFailure Errno.EBUSY
      else .operation (.addSeals file (held ||| added))

private def validate (kernel : KernelData) (arguments : Arguments)
    (descriptor : DescriptorContext kernel table) (limit : Recorded Nat) : Validation :=
  if arguments.command == Arguments.F_DUPFD ||
      arguments.command == Arguments.F_DUPFD_CLOEXEC then
    if arguments.argument.toInt < 0 then .fixedFailure Errno.EINVAL
    else
      let minimum := arguments.argument.toInt.toNat
      match limit.requireExcept .fcntlNofile with
      | .error fact => .gap fact.reason
      | .ok limit =>
        if limit ≤ minimum then .fixedFailure Errno.EINVAL
        else .duplicate minimum limit (arguments.command == Arguments.F_DUPFD_CLOEXEC)
  else if arguments.command == Arguments.F_GETFD then .operation .getfd
  else if arguments.command == Arguments.F_SETFD then
    .operation (.setfd (arguments.argument &&& Arguments.FD_CLOEXEC != 0))
  else if arguments.command == Arguments.F_GETFL then .operation .getfl
  else if arguments.command == Arguments.F_GET_SEALS then
    match FileInode.seals kernel descriptor with
    | .error reason => .gap reason
    | .ok none => .fixedFailure Errno.EINVAL
    | .ok (some (_, seals, _)) => .operation (.getSeals seals)
  else if arguments.command == Arguments.F_ADD_SEALS then addSeals kernel descriptor arguments.argument
  else if arguments.command == Arguments.F_SETFL then
    if unsupportedChange descriptor arguments.argument then
      .gap "fcntl F_SETFL changes unsupported status flags"
    else if setflNotPermitted kernel descriptor arguments.argument then
      .fixedFailure Errno.EPERM
    else .operation (.setfl arguments.argument)
  else .gap "unsupported fcntl command"

private def duplicateEffect (kernel : KernelData) (caller : Task) (descriptor : DescriptorContext kernel table)
    (closeOnExec : Bool) {minimum limit : Nat} {descriptorCeiling : Option Nat}
    (choice : DescriptorReservationChoice table limit descriptorCeiling minimum) : Effect :=
  match choice with
  | .reserved reservation =>
    let entry := { descriptor.entry with closeOnExec }
    let kernel := kernel.modifyFileTable caller.fileTable (·.insert reservation.descriptor entry)
    .returning (BitVec.ofNat 64 reservation.descriptor) kernel
  | .failed failure => .returning failure.error.toErrno.result kernel

private def effect (kernel : KernelData) (caller : Task) (descriptor : DescriptorContext kernel table) :
    Operation → Effect
  | .getfd =>
    .returning (BitVec.ofNat 64 (if descriptor.entry.closeOnExec then 1 else 0)) kernel
  | .setfd closeOnExec =>
    let entry := { descriptor.entry with closeOnExec }
    .returning 0 (kernel.modifyFileTable caller.fileTable (·.insert descriptor.descriptor entry))
  | .getfl => .returning (descriptor.openFile.status.setWidth 64) kernel
  | .setfl requestedStatus =>
    let status := (descriptor.openFile.status &&& ~~~settableStatus) |||
      (requestedStatus &&& settableStatus)
    let openFiles := kernel.openFiles.insert descriptor.entry.openFileId
      { descriptor.openFile with status }
    .returning 0 { kernel with openFiles }
  | .getSeals seals => .returning (seals.setWidth 64) kernel
  | .addSeals file seals =>
    .returning 0 { kernel with fileSystem := { kernel.fileSystem with
      metadata := kernel.fileSystem.metadata.modify file ({ · with seals := .known seals }) } }

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let some descriptor ← descriptorContext? kernel table arguments.descriptor.toNat
    | return Errno.EBADF.result
  if descriptor.openFile.hasFlag OpenFlags.O_PATH &&
      !pathCommandAllowed arguments.command then
    return Errno.EBADF.result
  let caller ← getCurrentTask
  let process ← getProcess
  match validate kernel arguments descriptor ((process.limits.limit RLIMIT_NOFILE).map (·.soft.toNat)) with
  | .fixedFailure error => return error.result
  | .gap reason => throw (.gap reason)
  | .operation operation => applyEffect (effect kernel caller descriptor operation)
  | .duplicate minimum limit closeOnExec =>
    let choice ← DescriptorReservationChoice.read table limit kernel.descriptorCeilingNat minimum
    applyEffect (duplicateEffect kernel caller descriptor closeOnExec choice)

end LinuxUser.Syscalls.Files.Fcntl
