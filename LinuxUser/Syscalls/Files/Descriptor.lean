import LinuxUser.KernelState
import LinuxUser.FileSystem.Implementation
import LinuxUser.Syscalls.Files.OpenFlags
import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls.Files

open FileTable


inductive DescriptorReservationError where
  | descriptorTableFull
  | growthFailed (error : FileTable.GrowthError)

def DescriptorReservationError.toErrno : DescriptorReservationError → Errno
  | .descriptorTableFull => Errno.EMFILE
  | .growthFailed error => error.toErrno

abbrev DescriptorReservationFailureAllowed (table : FileTable) (limit : Nat)
    (descriptorCeiling : Option Nat) (minimum : DescriptorNumber) :
    DescriptorReservationError → Prop
  | .descriptorTableFull => NoFree table limit minimum
  | .growthFailed error => table.lowestFreeFrom minimum < limit ∧
      FileTable.GrowthError.Allowed table descriptorCeiling (table.lowestFreeFrom minimum) error

structure DescriptorReservation (table : FileTable) (limit : Nat) (minimum : DescriptorNumber) where
  descriptor : DescriptorNumber
  lowest : LowestFree table limit minimum descriptor

structure DescriptorReservationFailure (table : FileTable) (limit : Nat)
    (descriptorCeiling : Option Nat) (minimum : DescriptorNumber) where
  error : DescriptorReservationError
  allowed : DescriptorReservationFailureAllowed table limit descriptorCeiling minimum error

inductive DescriptorReservationChoice (table : FileTable) (limit : Nat)
    (descriptorCeiling : Option Nat) (minimum : DescriptorNumber) where
  | reserved (reservation : DescriptorReservation table limit minimum)
  | failed (failure : DescriptorReservationFailure table limit descriptorCeiling minimum)

namespace DescriptorReservationChoice

def toAnswers {table : FileTable} {limit : Nat} {descriptorCeiling : Option Nat} {minimum : Nat}
    (choice : DescriptorReservationChoice table limit descriptorCeiling minimum) : List Answer :=
  match choice with
  | .reserved reservation => [.value reservation.descriptor]
  | .failed failure => [.error failure.error.toErrno]

def read (table : FileTable) (limit : Nat) (descriptorCeiling : Option Nat) (minimum : Nat) :
    SysM (DescriptorReservationChoice table limit descriptorCeiling minimum) := do
  match ← readAnswer with
  | .value descriptor =>
    if lowest : LowestFree table limit minimum descriptor then
      return .reserved ⟨descriptor, lowest⟩
    else throw (.input .invalid)
  | .error error =>
    if error = Errno.EMFILE then
      if full : DescriptorReservationFailureAllowed table limit descriptorCeiling minimum
          .descriptorTableFull then
        return .failed ⟨.descriptorTableFull, full⟩
      else if refused : DescriptorReservationFailureAllowed table limit descriptorCeiling minimum
          (.growthFailed .refused) then
        return .failed ⟨.growthFailed .refused, refused⟩
      else throw (.input .invalid)
    else if error = Errno.ENOMEM then
      if allowed : DescriptorReservationFailureAllowed table limit descriptorCeiling minimum
          (.growthFailed .outOfMemory) then
        return .failed ⟨.growthFailed .outOfMemory, allowed⟩
      else throw (.input .invalid)
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

end DescriptorReservationChoice

structure DescriptorContext (kernel : KernelData) (table : FileTable) where
  descriptor : DescriptorNumber
  entry : DescriptorEntry
  openFile : OpenFile
  descriptorPresent : table.descriptors.get? descriptor = some entry
  openFilePresent : kernel.openFiles.openFiles.get? entry.openFileId = some openFile

structure FileContext (kernel : KernelData) (table : FileTable) extends DescriptorContext kernel table where
  file : FileId
  metadata : FileMetadata
  targetIsFile : toDescriptorContext.openFile.target = .file file
  metadataPresent : kernel.fileSystem.metadata.get? file = some metadata

def isDangling (kernel : KernelData) (table : FileTable) (descriptor : DescriptorNumber) : Bool :=
  (table.descriptors.get? descriptor).any fun entry =>
    !kernel.openFiles.openFiles.contains entry.openFileId

def descriptorContext? (kernel : KernelData) (table : FileTable) (descriptor : DescriptorNumber) :
    SysM (Option (DescriptorContext kernel table)) :=
  match present : table.descriptors.get? descriptor with
  | none => pure none
  | some entry =>
    match openPresent : kernel.openFiles.openFiles.get? entry.openFileId with
    | none => pure none
    | some openFile => pure <| some {
      descriptor, entry, openFile, descriptorPresent := present, openFilePresent := openPresent }

def fileContext? (kernel : KernelData) {table : FileTable}
    (descriptor : DescriptorContext kernel table) : Option (FileContext kernel table) :=
  match target : descriptor.openFile.target with
  | .file file =>
    match present : kernel.fileSystem.metadata.get? file with
    | some metadata => some {
      descriptor with file, metadata, targetIsFile := target, metadataPresent := present }
    | none => none
  | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .driver _
  | .external => none

def deviceNodeGap {α : Type} (call : String) : SysM α :=
  throw (.gap s!"{call} of a device node, whose driver is outside the model")

def reachesDevtmpfsFile (metadata : FileMetadata) : Bool :=
  metadata.fileSystemType.any (·.properties.modelsOnlyDeviceNodes) &&
    metadata.kind != .directory && metadata.kind.specialDevice?.isNone

def isDeviceNodeOrDevtmpfsFile (metadata : FileMetadata) : Bool :=
  metadata.kind.specialDevice?.isSome || reachesDevtmpfsFile metadata

def gapOnDeviceNodeOrDevtmpfsFile (call : String) (metadata : FileMetadata) : SysM Unit := do
  if metadata.kind.specialDevice?.isSome then deviceNodeGap call
  if reachesDevtmpfsFile metadata then
    throw (.gap s!"{call} of a devtmpfs file that is not a device node, which the model does not specify")

private def featureFactsGap? (call : String) (metadata : FileMetadata) : Option String :=
  if metadata.encrypted.isNone || metadata.verity.isNone || metadata.dax.isNone then
    some s!"{call} inode feature facts are unknown"
  else if metadata.encrypted == some true || metadata.verity == some true ||
      metadata.dax == some true then
    some s!"{call} inode uses encryption, verity or DAX"
  else none

def checkedImplementation (call : String) (metadata : FileMetadata) :
    Except String FileSystemImplementation :=
  match metadata.fileSystemType with
  | none => .error s!"{call} filesystem type is unknown"
  | some type =>
    match type.properties.implementation, type.properties.modelsFileCalls with
    | some implementation, true =>
      match featureFactsGap? call metadata with
      | some reason => .error reason
      | none => .ok implementation
    | _, _ => .error s!"{call} filesystem is neither ext4 nor tmpfs"

def checkedOpenImplementation (metadata : FileMetadata) : Except String FileSystemImplementation :=
  match metadata.fileSystemType with
  | none => .error "open filesystem type is unknown"
  | some type =>
    match type.properties.implementation with
    | some implementation =>
      if metadata.kind.specialDevice?.isSome then .ok implementation else
      match featureFactsGap? "open" metadata with
      | some reason => .error reason
      | none => .ok implementation
    | none => .error "open filesystem is neither ext4 nor tmpfs"

def implementationOf (metadata : FileMetadata) : Option FileSystemImplementation :=
  metadata.fileSystemType.bind (·.properties.implementation)

def gapOnDirectTransfer {kernel : KernelData} {table : FileTable} (call : String)
    (file : FileContext kernel table) : SysM Unit := do
  if file.metadata.kind == .regular && file.openFile.hasFlag OpenFlags.O_DIRECT &&
      !(implementationOf file.metadata).any (·.buffersDirectIo) then
    throw (.gap s!"{call} through an O_DIRECT description")

def modeledImplementation (type : FileSystemType) : Option FileSystemImplementation :=
  if type.properties.modelsFileCalls then type.properties.implementation else none

def refusesTerminalIoctls (files : FileSystem) (file : FileId) : Bool :=
  match files.metadata.get? file with
  | some metadata =>
    (metadata.kind == .regular || metadata.kind == .directory) &&
      metadata.fileSystemType.any (·.properties.refusesTerminalIoctls)
  | none => false

def openDescription? (fd : BitVec 32) : SysM (Option (OpenFileId × OpenFile)) := do
  let some context ← descriptorContext? (← get).kernel (← getFileTable) fd.toNat | return none
  if context.openFile.hasFlag OpenFlags.O_PATH then return none
  return some (context.entry.openFileId, context.openFile)

def resourceLimit (resource : Nat) : SysM ResourceLimit := do
  ((← getProcess).limits.limit resource).require (.resourceLimit "file operation" resource)

def createDescriptor (target : OpenTarget) (flags : BitVec 32)
    (createObject : SysM (Option Errno) := pure none) : SysM (BitVec 64) := do
  if ← readIfNext (.error Errno.ENOMEM) then
    return Errno.ENOMEM.result
  let table ← getFileTable
  let limit ← resourceLimit RLIMIT_NOFILE
  match ← DescriptorReservationChoice.read table limit.soft.toNat
      (← get).kernel.descriptorCeilingNat 0 with
  | .failed failure => return failure.error.toErrno.result
  | .reserved reservation =>
    if let some error ← createObject then return error.result
    if let some error := (← peekError?) then
      if error != Errno.ENOMEM && error != Errno.ENFILE then throw (.input .invalid)
      let _ ← readAnswer
      return error.result
    setKernel <| (← get).kernel.installOpenFile (← getCurrentTask).fileTable reservation.descriptor
      { target, offset := 0, status := flags &&& ~~~OpenFlags.O_CLOEXEC }
      (flags &&& OpenFlags.O_CLOEXEC != 0)
    return BitVec.ofNat 64 reservation.descriptor

end LinuxUser.Syscalls.Files
