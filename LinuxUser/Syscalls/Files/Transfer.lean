import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Limits
import LinuxUser.Syscalls.SendSignal

namespace LinuxUser.Syscalls.Files

def maxRwCount : Nat := 0x7ffff000

def maxNonLfs : Nat := 2 ^ 31 - 1


def TransferRangeValid (position request : Nat) : Prop :=
  position + request ≤ maxFileOffset

instance (position request : Nat) : Decidable (TransferRangeValid position request) := by
  unfold TransferRangeValid
  infer_instance

def transferRange? (position request : Nat) :
    Option (PLift (TransferRangeValid position request)) :=
  if valid : TransferRangeValid position request then some ⟨valid⟩ else none

def transferBound (request available bufferPrefix : Nat) : Nat :=
  min request (min maxRwCount (min available bufferPrefix))

def ttyWriteChunk : Nat := 2048

def ttyWriteCount (request readable : Nat) : Nat :=
  let count := min request maxRwCount
  if count ≤ readable then count else readable / ttyWriteChunk * ttyWriteChunk

def nonblockingTtyWriteCount (request readable : Nat) : Nat :=
  let count := min request maxRwCount
  if count ≤ readable then count
  else if ttyWriteChunk ≤ readable then readable
  else 0

def ttyWriteBound (nonblocking : Bool) (request readable : Nat) : Nat :=
  if nonblocking then nonblockingTtyWriteCount request readable else ttyWriteCount request readable

inductive TtyWriteAllocationChoice (count : Nat) where
  | available
  | outOfMemory (nonempty : count ≠ 0)

namespace TtyWriteAllocationChoice

def toAnswers {count : Nat} : TtyWriteAllocationChoice count → List Answer
  | .available => []
  | .outOfMemory _ => [.error Errno.ENOMEM]

def read (count : Nat) : SysM (TtyWriteAllocationChoice count) := do
  if nonempty : count ≠ 0 then
    match ← peekError? with
    | some error =>
      if error = Errno.ENOMEM then
        let _ ← readAnswer
        return .outOfMemory nonempty
      else return .available
    | _ => return .available
  else return .available

end TtyWriteAllocationChoice

inductive TtyWriteAttemptChoice where
  | proceeds
  | wouldBlock

namespace TtyWriteAttemptChoice

def toAnswers : TtyWriteAttemptChoice → List Answer
  | .proceeds => []
  | .wouldBlock => [.error Errno.EAGAIN]

def read : SysM TtyWriteAttemptChoice := do
  match ← peekError? with
  | some error =>
    if error = Errno.EAGAIN then
      let _ ← readAnswer
      return .wouldBlock
    else return .proceeds
  | _ => return .proceeds

end TtyWriteAttemptChoice

structure TtyWriteRoomChoice (bound : Nat) where
  count : Nat
  positive : 0 < count
  bounded : count ≤ bound

namespace TtyWriteRoomChoice

def toAnswers {bound : Nat} (choice : TtyWriteRoomChoice bound) : List Answer :=
  [.value choice.count]

def read (bound : Nat) : SysM (TtyWriteRoomChoice bound) := do
  let .value count ← readAnswer | throw (.input .invalid)
  if positive : 0 < count then
    if bounded : count ≤ bound then return { count, positive, bounded }
  throw (.input .invalid)

end TtyWriteRoomChoice

inductive TtyWriteChoice (nonblocking : Bool) (request bound : Nat) where
  | wouldBlock (isNonblocking : nonblocking = true)
  | outOfMemory (nonempty : request ≠ 0)
  | blocking (isBlocking : nonblocking = false)
  | nonblockingEmpty (isNonblocking : nonblocking = true) (emptyBound : bound = 0)
  | nonblockingWritten (isNonblocking : nonblocking = true) (room : TtyWriteRoomChoice bound)
  | nonblockingFull (isNonblocking : nonblocking = true) (nonempty : bound ≠ 0)

namespace TtyWriteChoice

def toAnswers {nonblocking : Bool} {request bound : Nat} :
    TtyWriteChoice nonblocking request bound → List Answer
  | .wouldBlock _ => TtyWriteAttemptChoice.wouldBlock.toAnswers
  | .outOfMemory nonempty => (TtyWriteAllocationChoice.outOfMemory nonempty).toAnswers
  | .blocking _ => []
  | .nonblockingEmpty _ _ => []
  | .nonblockingWritten _ room => room.toAnswers
  | .nonblockingFull _ _ => [.value 0]

def read (nonblocking : Bool) (request bound : Nat)
    (checkAccess : Nat → SysM Unit := fun _ => pure ()) :
    SysM (TtyWriteChoice nonblocking request bound) := do
  let total := min request maxRwCount
  if hNb : nonblocking = true then
    if (← TtyWriteAttemptChoice.read) matches .wouldBlock then
      return .wouldBlock hNb
    if ← answerAhead (.error Errno.EAGAIN) then
      throw (.input .invalid)
    match ← TtyWriteAllocationChoice.read request with
    | .outOfMemory nonempty => return .outOfMemory nonempty
    | .available =>
      if ← answerAhead (.error Errno.ENOMEM) then
        throw (.input .invalid)
      if total != 0 then
        checkAccess (min total ttyWriteChunk)
      if hZero : bound = 0 then return .nonblockingEmpty hNb hZero
      else
        let .value count ← readAnswer | throw (.input .invalid)
        if count = 0 then return .nonblockingFull hNb hZero
        if positive : 0 < count then
          if count ≤ total then
            checkAccess (min total (count + ttyWriteChunk))
            if bounded : count ≤ bound then
              return .nonblockingWritten hNb { count, positive, bounded }
        throw (.input .invalid)
  else
    have hBl : nonblocking = false := Bool.eq_false_iff.mpr hNb
    match ← TtyWriteAllocationChoice.read request with
    | .outOfMemory nonempty => return .outOfMemory nonempty
    | .available =>
      if ← answerAhead (.error Errno.ENOMEM) then
        throw (.input .invalid)
      if total != 0 then
        checkAccess total
      return .blocking hBl

end TtyWriteChoice

abbrev BoundedCount (bound : Nat) := { count : Nat // count ≤ bound }

structure TransferCount (bound : Nat) (zeroAllowed : Prop) where
  val : Nat
  bounded : val ≤ bound
  allowedOfZero : val = 0 → zeroAllowed

def transferCount? (count bound : Nat) (zeroAllowed : Prop) [Decidable zeroAllowed] :
    Option (TransferCount bound zeroAllowed) :=
  if bounded : count ≤ bound then
    if allowed : count = 0 → zeroAllowed then some ⟨count, bounded, allowed⟩ else none
  else none

inductive ReadError where
  | copyFault
  | outOfMemory
  | io
  | corruption
  deriving BEq

namespace ReadError

def toErrno : ReadError → Errno
  | .copyFault => .EFAULT
  | .outOfMemory => .ENOMEM
  | .io => .EIO
  | .corruption => .EUCLEAN

def ofErrno? (error : Errno) : Option ReadError :=
  if error == Errno.EFAULT then some .copyFault
  else if error == Errno.ENOMEM then some .outOfMemory
  else if error == Errno.EIO then some .io
  else if error == Errno.EUCLEAN then some .corruption
  else none

end ReadError

def fileSizeExceeded (limit : ResourceLimit) (position request : Nat) : Bool :=
  limit.soft != -1 && limit.soft.toNat ≤ position && 0 < request

abbrev FileSizeExceeded (limit : ResourceLimit) (position request : Nat) : Prop :=
  fileSizeExceeded limit position request = true

def failAtFileSizeLimit : SysM (BitVec 64) := do
  SendSignal.sendFileSizeSignal
  return Errno.EFBIG.result

def fileSizeAvailable (limit : ResourceLimit) (position request : Nat) : Nat :=
  if limit.soft == -1 then request else limit.soft.toNat - position

inductive WriteError where
  | copyFault
  | outOfMemory
  | noSpace
  | quotaExceeded
  | fileTooLarge
  | textFileBusy
  | emergencyReadOnly
  | sealDenied
  | ioBeforeMetadataUpdate
  | corruptionBeforeMetadataUpdate
  | badChecksumBeforeMetadataUpdate
  | ioAfterMetadataUpdate
  | corruptionAfterMetadataUpdate
  | badChecksumAfterMetadataUpdate
  deriving BEq

namespace WriteError

def toErrno : WriteError → Errno
  | .copyFault => .EFAULT
  | .outOfMemory => .ENOMEM
  | .noSpace => .ENOSPC
  | .quotaExceeded => .EDQUOT
  | .fileTooLarge => .EFBIG
  | .textFileBusy => .ETXTBSY
  | .emergencyReadOnly => .EROFS
  | .sealDenied => .EPERM
  | .ioBeforeMetadataUpdate | .ioAfterMetadataUpdate => .EIO
  | .corruptionBeforeMetadataUpdate | .corruptionAfterMetadataUpdate => .EUCLEAN
  | .badChecksumBeforeMetadataUpdate | .badChecksumAfterMetadataUpdate => .EBADMSG

private def ofPhaseFreeErrno? (error : Errno) : Option WriteError :=
  if error == Errno.EFAULT then some .copyFault
  else if error == Errno.ENOMEM then some .outOfMemory
  else if error == Errno.ENOSPC then some .noSpace
  else if error == Errno.EDQUOT then some .quotaExceeded
  else if error == Errno.EFBIG then some .fileTooLarge
  else if error == Errno.ETXTBSY then some .textFileBusy
  else if error == Errno.EROFS then some .emergencyReadOnly
  else if error == Errno.EPERM then some .sealDenied
  else none

def allowedFor (error : WriteError) (metadata : FileMetadata) : Bool :=
  if error == .sealDenied then
    metadata.seals.holdsAny FileSeals.F_SEAL_GROW
  else (error != .emergencyReadOnly && error != .badChecksumBeforeMetadataUpdate &&
      error != .badChecksumAfterMetadataUpdate) ||
    (metadata.kind == .regular && (implementationOf metadata).any (·.journalErrors))

def toAnswers (error : WriteError) : List Answer :=
  match error with
  | .ioBeforeMetadataUpdate | .corruptionBeforeMetadataUpdate | .badChecksumBeforeMetadataUpdate =>
    [.error error.toErrno, .flag false]
  | .ioAfterMetadataUpdate | .corruptionAfterMetadataUpdate | .badChecksumAfterMetadataUpdate =>
    [.error error.toErrno, .flag true]
  | _ => [.error error.toErrno]

def read (error : Errno) : SysM WriteError := do
  if error == Errno.EIO then
    match ← readAnswer with
    | .flag false => return .ioBeforeMetadataUpdate
    | .flag true => return .ioAfterMetadataUpdate
    | _ => throw (.input .invalid)
  else if error == Errno.EUCLEAN then
    match ← readAnswer with
    | .flag false => return .corruptionBeforeMetadataUpdate
    | .flag true => return .corruptionAfterMetadataUpdate
    | _ => throw (.input .invalid)
  else if error == Errno.EBADMSG then
    match ← readAnswer with
    | .flag false => return .badChecksumBeforeMetadataUpdate
    | .flag true => return .badChecksumAfterMetadataUpdate
    | _ => throw (.input .invalid)
  else
    let some failure := ofPhaseFreeErrno? error | throw (.input .invalid)
    return failure

def removesFilePrivileges : WriteError → Bool
  | .sealDenied | .copyFault | .outOfMemory | .noSpace | .quotaExceeded |
      .ioAfterMetadataUpdate | .corruptionAfterMetadataUpdate |
      .badChecksumAfterMetadataUpdate => true
  | .fileTooLarge | .textFileBusy | .ioBeforeMetadataUpdate |
      .corruptionBeforeMetadataUpdate | .badChecksumBeforeMetadataUpdate |
      .emergencyReadOnly => false

def mayFollowProgress : WriteError → Bool
  | .sealDenied | .copyFault | .noSpace | .quotaExceeded | .ioAfterMetadataUpdate |
      .corruptionAfterMetadataUpdate | .badChecksumAfterMetadataUpdate => true
  | .outOfMemory | .fileTooLarge | .textFileBusy | .ioBeforeMetadataUpdate |
      .corruptionBeforeMetadataUpdate | .badChecksumBeforeMetadataUpdate |
      .emergencyReadOnly => false

def readBeforeSizeCeiling (metadata : FileMetadata) : SysM WriteError := do
  match ← peekAnswer? with
  | none => return .fileTooLarge
  | some (.error error) =>
    let _ ← readAnswer
    let failure ← read error
    unless failure.allowedFor metadata && !failure.removesFilePrivileges do
      throw (.input .invalid)
    return failure
  | _ => throw (.input .invalid)

def readBeforeSeal (metadata : FileMetadata) (changesPrivileges : Bool) : SysM WriteError := do
  match ← peekAnswer? with
  | none => return .sealDenied
  | some (.error error) =>
    unless error == Errno.ENOMEM && metadata.hasAcl && changesPrivileges do
      throw (.input .invalid)
    let _ ← readAnswer
    return .outOfMemory
  | _ => throw (.input .invalid)

def readAtFileSizeLimit (metadata : FileMetadata) : SysM (BitVec 64) := do
  match ← peekError? with
  | some error =>
    if error == Errno.EAGAIN then return ← failAtFileSizeLimit
    let failure ← readBeforeSizeCeiling metadata
    if failure == .fileTooLarge then throw (.input .invalid)
    return failure.toErrno.result
  | _ => failAtFileSizeLimit

end WriteError

structure ReadTransferContext where
  space : AddressSpace
  file : FileId
  kind : FileKind
  buffer : Nat
  request : Nat
  position : Nat

structure ReadRegularContext (kernel : KernelData) (context : ReadTransferContext) where
  size : Nat
  pages : Std.TreeMap Nat BackingStore.PageId compare
  regular : context.kind = .regular
  contentsPresent : kernel.fileSystem.contents.get? context.file = some (.known size pages)
  bound : Nat
  bound_eq : bound = transferBound context.request (size - context.position)
    (context.space.readPrefix kernel.backing .write context.buffer context.request).bytes.length

structure ReadTransferSuccess (kernel : KernelData) (context : ReadTransferContext) where
  regular : ReadRegularContext kernel context
  count : TransferCount regular.bound (context.request = 0 ∨ regular.size ≤ context.position)

structure ReadTransferStopped (kernel : KernelData) (context : ReadTransferContext) where
  regular : ReadRegularContext kernel context
  copied : BoundedCount regular.bound

def readRegularContext? (kernel : KernelData) (context : ReadTransferContext) :
    Option (ReadRegularContext kernel context) :=
  match regular : context.kind with
  | .regular =>
    match present : kernel.fileSystem.contents.get? context.file with
    | some (.known size pages) =>
      let bound := transferBound context.request (size - context.position)
        (context.space.readPrefix kernel.backing .write context.buffer context.request).bytes.length
      some { size, pages, regular, contentsPresent := present, bound, bound_eq := rfl }
    | some (.unknown _) | none => none
  | .directory | .symbolicLink _ | .device _ => none

def shownFileBytes (page index start length : Nat) : Option (Nat × Nat) :=
  let pageSize := BackingStore.pageSize
  let first := max start (page * pageSize)
  let last := min (start + length) ((page + 1) * pageSize)
  if first < last then some (index * pageSize + (first - page * pageSize), last - first) else none

def ReadRegularContext.destinationFollowsSource {kernel : KernelData}
    {context : ReadTransferContext} (regular : ReadRegularContext kernel context) : Bool :=
  let readEnd := min (context.position + context.request) regular.size
  context.request != 0 &&
    context.space.mappings.toList.any fun (page, mapping) =>
      match mapping.kind with
      | .sharedFile target _ =>
        target.file == context.file &&
          (shownFileBytes page target.index context.buffer context.request).any fun (shown, count) =>
            shown < readEnd && context.position < shown + count
      | _ => false

def ReadRegularContext.checkDestination {kernel : KernelData} {context : ReadTransferContext}
    (regular : ReadRegularContext kernel context) : SysM Unit :=
  checkUserAccess .write context.buffer
    (transferBound context.request (regular.size - context.position) context.request)

def readTransferBytes (kernel : KernelData) {context : ReadTransferContext}
    (regular : ReadRegularContext kernel context) (count : Nat) : List UInt8 :=
  (FileContents.known regular.size regular.pages).read kernel.backing context.position count
    |>.getD []

structure WriteTransferContext where
  space : AddressSpace
  limit : ResourceLimit
  file : FileId
  kind : FileKind
  openFile : OpenFile
  buffer : Nat
  request : Nat
  position : Nat
  seals : FileSeals := .unknown
  maxBytes : Option MaxBytesBounds := none

def largeFolioChunk : Nat := 512 * BackingStore.pageSize

def growSealAvailableIn (chunk : Nat) (seals : FileSeals) (size position count : Nat) : Nat :=
  if seals.holdsAny FileSeals.F_SEAL_GROW && size < position + count then
    size / chunk * chunk - position
  else count

def growSealAvailable (seals : FileSeals) (size position count : Nat) : Nat :=
  growSealAvailableIn BackingStore.pageSize seals size position count

def growSealStops (seals : FileSeals) (size position count written : Nat) : Bool :=
  seals.holdsAny FileSeals.F_SEAL_GROW && size < position + count &&
    (written == growSealAvailable seals size position count ||
      written == growSealAvailableIn largeFolioChunk seals size position count)

def sealRefuses (seals : FileSeals) (size position count : Nat) : Bool :=
  0 < count && (seals.writeSealed ||
    growSealAvailable seals size position count == 0)

def writeMaximum (openFile : OpenFile) (maxBytes : Option MaxBytesBounds) : Nat :=
  if openFile.hasFlag OpenFlags.O_LARGEFILE then
    min maxFileOffset ((maxBytes.map (·.high)).getD maxFileOffset)
  else maxNonLfs

def ceilingMayRefuse (maxBytes : Option MaxBytesBounds) (position : Option Nat) : Bool :=
  match maxBytes, position with
  | some bounds, some position => bounds.low ≤ position
  | _, _ => true

def truncatedCount (openFile : OpenFile) (maxBytes : Option MaxBytesBounds)
    (limit : ResourceLimit) (position request : Nat) : Nat :=
  min request (min maxRwCount
    (min (fileSizeAvailable limit position request) (writeMaximum openFile maxBytes - position)))

structure WriteKnownContext (kernel : KernelData) (context : WriteTransferContext) where
  size : Nat
  pages : Std.TreeMap Nat BackingStore.PageId compare
  regular : context.kind = .regular
  contentsPresent : kernel.fileSystem.contents.get? context.file = some (.known size pages)

def WriteKnownContext.effectivePosition {kernel : KernelData}
    {context : WriteTransferContext} (known : WriteKnownContext kernel context) : Nat :=
  if context.openFile.hasFlag OpenFlags.O_APPEND then known.size else context.position

structure WriteRegularContext (kernel : KernelData) (context : WriteTransferContext)
    extends WriteKnownContext kernel context where
  limitPassed : ¬FileSizeExceeded context.limit
    toWriteKnownContext.effectivePosition context.request
  readablePrefix : Nat
  readablePrefix_eq : readablePrefix =
    (context.space.readPrefix kernel.backing .read context.buffer context.request).bytes.length
  bound : Nat
  bound_eq : let position := toWriteKnownContext.effectivePosition
    bound = min context.request (min maxRwCount
      (min (fileSizeAvailable context.limit position context.request)
        (min (growSealAvailable context.seals size position
            (truncatedCount context.openFile context.maxBytes context.limit position context.request))
          readablePrefix)))

structure WriteTransferSuccess (kernel : KernelData) (context : WriteTransferContext) where
  regular : WriteRegularContext kernel context
  count : TransferCount regular.bound
    (context.request = 0 ∨ regular.readablePrefix = 0)

structure WriteTransferStopped (kernel : KernelData) (context : WriteTransferContext) where
  regular : WriteRegularContext kernel context
  error : WriteError
  progressAllowed : error.mayFollowProgress = true
  written : BoundedCount regular.bound

def writeKnownContext? (kernel : KernelData) (context : WriteTransferContext) :
    Option (WriteKnownContext kernel context) :=
  match regular : context.kind with
  | .regular =>
    match present : kernel.fileSystem.contents.get? context.file with
    | some (.known size pages) =>
      some {
        size := size
        pages := pages
        regular := regular
        contentsPresent := present }
    | some (.unknown _) | none => none
  | .directory | .symbolicLink _ | .device _ => none

def WriteKnownContext.growSealStops {kernel : KernelData} {context : WriteTransferContext}
    (known : WriteKnownContext kernel context) (written : Nat) : Bool :=
  Files.growSealStops context.seals known.size known.effectivePosition
    (truncatedCount context.openFile context.maxBytes context.limit known.effectivePosition context.request) written

def writePosition? (kernel : KernelData) (file : FileId) (openFile : OpenFile) (position : Nat) :
    Option Nat :=
  if openFile.hasFlag OpenFlags.O_APPEND then
    (kernel.fileSystem.contents.get? file).bind FileContents.size?
  else some position

def WriteError.allowedAfter {kernel : KernelData} {context : WriteTransferContext}
    (failure : WriteError) (metadata : FileMetadata)
    (known : Option (WriteKnownContext kernel context)) (written : Nat) : Bool :=
  failure.allowedFor metadata &&
    (failure != .sealDenied || known.any (·.growSealStops written)) &&
    (failure != .fileTooLarge || ceilingMayRefuse metadata.maxBytes.toOption
      (writePosition? kernel context.file context.openFile context.position))

def sourceFollowsFile (space : AddressSpace) (file : FileId)
    (size position changed source length : Nat) : Bool :=
  let changedEnd := position + changed
  length != 0 &&
    space.mappings.toList.any fun (page, mapping) =>
      let follows := match mapping.kind, mapping.fileState with
        | .privateFile shown, .file | .sharedFile shown _, _ => some shown
        | _, _ => none
      match follows with
      | some shown =>
        shown.file == file &&
          (shownFileBytes page shown.index source length).any fun (offset, count) =>
            (offset < changedEnd && position < offset + count) ||
              (BackingStore.pageCount size ≤ shown.index &&
                shown.index ≤ (changedEnd - 1) / BackingStore.pageSize)
      | none => false

def WriteKnownContext.sourceFollowsTarget {kernel : KernelData} {context : WriteTransferContext}
    (known : WriteKnownContext kernel context) : Bool :=
  let count := truncatedCount context.openFile context.maxBytes context.limit
    known.effectivePosition context.request
  sourceFollowsFile context.space context.file known.size known.effectivePosition count
    context.buffer count

def immutableRefusal? (call : String) (metadata : FileMetadata) : SysM (Option (BitVec 64)) := do
  unless metadata.immutable do return none
  let some implementation := implementationOf metadata
    | throw (.gap s!"{call} to an immutable file on a filesystem that is neither ext4 nor tmpfs")
  unless implementation.refusesImmutable do return none
  match ← peekAnswer? with
  | none => return some Errno.EPERM.result
  | some (.error error) =>
    let _ ← readAnswer
    let failure ← WriteError.read error
    unless failure == .emergencyReadOnly || failure == .ioBeforeMetadataUpdate ||
        failure == .outOfMemory do
      throw (.input .invalid)
    return some failure.toErrno.result
  | some _ => throw (.input .invalid)

def limitRefusal? (metadata : FileMetadata) (openFile : OpenFile) (limit : ResourceLimit)
    (position request : Nat) : SysM (Option (BitVec 64)) := do
  if FileSizeExceeded limit position request then
    return some (← WriteError.readAtFileSizeLimit metadata)
  if 0 < request && writeMaximum openFile metadata.maxBytes.toOption ≤ position then
    return some (← WriteError.readBeforeSizeCeiling metadata).toErrno.result
  return none

def writeRefusal? (kernel : KernelData) (call : String) (metadata : FileMetadata)
    (credentials : Credentials) (file : FileId) (openFile : OpenFile) (limit : ResourceLimit)
    (seals : FileSeals) (size position request : Nat) (sourceFollows : Bool)
    (checkSource : Nat → SysM Unit) : SysM (Option (BitVec 64)) := do
  if let some result ← limitRefusal? metadata openFile limit position request then
    return some result
  if sealRefuses metadata.seals size position (truncatedCount openFile metadata.maxBytes.toOption limit position request) then
    kernel.hostFacts.fileIdentitiesMapped.requireHolds (.fileIdentities call)
    let failure ← WriteError.readBeforeSeal metadata
      (metadata.removePrivileges credentials != metadata)
    return some (← applyEffect (.returning failure.toErrno.result
      (kernel.removeFilePrivileges file credentials)))
  if sourceFollows then
    throw (.gap s!"{call} from a mapping of the file pages it changes")
  checkSource (min request (min maxRwCount (min (fileSizeAvailable limit position request)
    (growSealAvailable seals size position (truncatedCount openFile metadata.maxBytes.toOption limit position request)))))
  return none

def WriteKnownContext.refusal? {kernel : KernelData} {context : WriteTransferContext}
    (known : WriteKnownContext kernel context) (call : String) (metadata : FileMetadata)
    (credentials : Credentials) : SysM (Option (BitVec 64)) :=
  writeRefusal? kernel call metadata credentials context.file context.openFile context.limit
    context.seals known.size known.effectivePosition context.request known.sourceFollowsTarget
    (checkUserAccess .read context.buffer)

def requireUnsealedWrite (call : String) (seals : FileSeals) : SysM Unit := do
  if seals.writeSealed || seals.holdsAny FileSeals.F_SEAL_GROW then
    throw (.gap s!"{call} to a sealed file whose contents are unknown")

def writeRegularContext? (kernel : KernelData) (context : WriteTransferContext)
    (known : WriteKnownContext kernel context) : Option (WriteRegularContext kernel context) :=
  if exceeded : FileSizeExceeded context.limit known.effectivePosition context.request then none
  else
    let readablePrefix :=
      (context.space.readPrefix kernel.backing .read context.buffer context.request).bytes.length
    let bound := min context.request (min maxRwCount
      (min (fileSizeAvailable context.limit known.effectivePosition context.request)
        (min (growSealAvailable context.seals known.size known.effectivePosition
            (truncatedCount context.openFile context.maxBytes context.limit known.effectivePosition context.request))
          readablePrefix)))
    some { known with
      limitPassed := exceeded
      readablePrefix := readablePrefix
      readablePrefix_eq := rfl
      bound := bound
      bound_eq := rfl }

def writeTransferBytes (kernel : KernelData) (context : WriteTransferContext)
    (count : Nat) : List UInt8 :=
  (context.space.readPrefix kernel.backing .read context.buffer count).bytes

inductive TransferDirection where
  | read
  | write

inductive TransferPosition where
  | current
  | explicit

universe uBefore uSuccess uStopped

inductive TransferChoice (direction : TransferDirection) (position : TransferPosition)
    (BeforeTransfer : Sort uBefore) (Success : Sort uSuccess) (Stopped : Sort uStopped) where
  | failedBeforeTransfer (failure : BeforeTransfer)
  | transferred (success : Success)
  | stoppedDuringTransfer (stopped : Stopped)

def faultsAtFirstByte (request size position bound : Nat) : Bool :=
  request != 0 && position < size && bound == 0

def readTransferAnswers {kernel : KernelData} {context : ReadTransferContext}
    {position : TransferPosition}
    (choice : TransferChoice .read position ReadError (ReadTransferSuccess kernel context)
      (ReadTransferStopped kernel context)) : List Answer :=
  match choice with
  | .failedBeforeTransfer failure => [.error failure.toErrno]
  | .transferred success => [.value success.count.val, .ok]
  | .stoppedDuringTransfer stopped =>
    if faultsAtFirstByte context.request stopped.regular.size context.position
        stopped.regular.bound then [.value 0, .ok]
    else [.value stopped.copied.val, .error Errno.EFAULT]

def readTransferChoice (call : String) (position : TransferPosition)
    (kernel : KernelData) (context : ReadTransferContext)
    (regular : Option (ReadRegularContext kernel context)) :
    SysM (TransferChoice .read position ReadError (ReadTransferSuccess kernel context)
      (ReadTransferStopped kernel context)) := do
  match ← readAnswer with
  | .error error =>
    let some failure := ReadError.ofErrno? error | throw (.input .invalid)
    if context.request = 0 && failure != .io then throw (.input .invalid)
    if failure == .copyFault && regular.any fun regular =>
        faultsAtFirstByte context.request regular.size context.position regular.bound then
      throw (.input .invalid)
    return .failedBeforeTransfer failure
  | .value count =>
    let some regular := regular | throw (.gap s!"regular-file {call} contents are unknown")
    if bounded : count ≤ regular.bound then
      match ← readAnswer with
      | .ok =>
        let zeroAllowed := context.request = 0 ∨ regular.size ≤ context.position
        if faultsAtFirstByte context.request regular.size context.position regular.bound then
          return .stoppedDuringTransfer ⟨regular, ⟨count, bounded⟩⟩
        let some count := transferCount? count regular.bound zeroAllowed
          | throw (.input .invalid)
        return .transferred ⟨regular, count⟩
      | .error error =>
        if context.request = 0 ||
            faultsAtFirstByte context.request regular.size context.position regular.bound then
          throw (.input .invalid)
        if _fault : error = Errno.EFAULT then
          return .stoppedDuringTransfer ⟨regular, ⟨count, bounded⟩⟩
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

def writeTransferAnswers {kernel : KernelData} {context : WriteTransferContext}
    {position : TransferPosition}
    (choice : TransferChoice .write position WriteError (WriteTransferSuccess kernel context)
      (WriteTransferStopped kernel context)) : List Answer :=
  match choice with
  | .failedBeforeTransfer failure => failure.toAnswers
  | .transferred success => [.value success.count.val, .ok]
  | .stoppedDuringTransfer stopped =>
    [.value stopped.written.val] ++ stopped.error.toAnswers

def writeTransferChoice (call : String) (position : TransferPosition)
    (kernel : KernelData) (context : WriteTransferContext) (metadata : FileMetadata)
    (regular : Option (WriteRegularContext kernel context)) :
    SysM (TransferChoice .write position WriteError (WriteTransferSuccess kernel context)
      (WriteTransferStopped kernel context)) := do
  if context.request != 0 && metadata.kind == .regular then
    kernel.hostFacts.fileIdentitiesMapped.requireHolds (.fileIdentities call)
  match ← readAnswer with
  | .error error =>
    let failure ← WriteError.read error
    if context.request = 0 && failure != .textFileBusy &&
        failure != .ioBeforeMetadataUpdate && failure != .emergencyReadOnly then
      throw (.input .invalid)
    unless failure.allowedAfter metadata
        (regular.map (·.toWriteKnownContext)) 0 do throw (.input .invalid)
    return .failedBeforeTransfer failure
  | .value count =>
    let some regular := regular | throw (.gap s!"regular-file {call} contents are unknown")
    if bounded : count ≤ regular.bound then
      match ← readAnswer with
      | .ok =>
        let zeroAllowed := context.request = 0 ∨ regular.readablePrefix = 0
        let some count := transferCount? count regular.bound zeroAllowed
          | throw (.input .invalid)
        return .transferred ⟨regular, count⟩
      | .error error =>
        if context.request = 0 then throw (.input .invalid)
        let failure ← WriteError.read error
        unless failure.allowedAfter metadata
            (some regular.toWriteKnownContext) count do throw (.input .invalid)
        if allowed : failure.mayFollowProgress = true then
          return .stoppedDuringTransfer ⟨regular, failure, allowed, ⟨count, bounded⟩⟩
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    else throw (.input .invalid)
  | _ => throw (.input .invalid)

end LinuxUser.Syscalls.Files
