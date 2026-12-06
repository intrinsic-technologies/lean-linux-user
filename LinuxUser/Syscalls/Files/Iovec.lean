import LinuxUser.Syscalls.Files.Transfer
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Files

def maxIovCount : Nat := 1024

def fastIovCount : Nat := 8

inductive IovecAllocationChoice (count : Nat) where
  | available
  | outOfMemory (requiresAllocation : fastIovCount < count)

namespace IovecAllocationChoice

def toAnswers {count : Nat} : IovecAllocationChoice count → List Answer
  | .available => []
  | .outOfMemory _ => [.error Errno.ENOMEM]

def read (count : Nat) : SysM (IovecAllocationChoice count) := do
  if requiresAllocation : fastIovCount < count then
    match ← peekError? with
    | some error =>
      if error = Errno.ENOMEM then
        let _ ← readAnswer
        return .outOfMemory requiresAllocation
      else return .available
    | _ => return .available
  else return .available

end IovecAllocationChoice

abbrev Iovec := UserBuffer

def Iovec.size : Nat := 16

def Iovec.lengthOffset : Nat := 8

structure ImportedIovecs where
  buffers : List Iovec
  request : Nat
  deriving DecidableEq, BEq

def decodeIovec (bytes : List UInt8) : Iovec :=
  ⟨littleEndianAt bytes 0 8, littleEndianAt bytes Iovec.lengthOffset 8⟩

def copyIovecs (vector : Nat) (count : Nat) : SysM (Except Errno (List Iovec)) := do
  unless AddressSpace.isUserRange vector (Iovec.size * count) do return .error Errno.EFAULT
  let rec loop : Nat → List Iovec → SysM (Except Errno (List Iovec))
    | 0, copied => pure (.ok copied.reverse)
    | remaining + 1, copied => do
      let address := vector + Iovec.size * copied.length
      let lengthAt := address + Iovec.lengthOffset
      checkUserAccess .read lengthAt wordSize
      unless ((← getAddressSpace).readBytes (← get).kernel.backing lengthAt wordSize).isSome do
        return .error Errno.EFAULT
      let some bytes ← readUserBytes (BitVec.ofNat 64 address) Iovec.size | return .error Errno.EFAULT
      let iovec := decodeIovec bytes
      if 2 ^ 63 ≤ iovec.length then return .error Errno.EINVAL
      loop remaining (iovec :: copied)
  loop count []

private def clampIovecs :
    List Iovec → Nat → List Iovec → Except Errno ImportedIovecs
  | [], request, reversed => .ok ⟨reversed.reverse, request⟩
  | buffer :: rest, request, reversed => do
    unless AddressSpace.isUserRange buffer.address buffer.length do throw Errno.EFAULT
    let length := min buffer.length (maxRwCount - request)
    clampIovecs rest (request + length) (⟨buffer.address, length⟩ :: reversed)

def importIovecs (buffers : List Iovec) : Except Errno ImportedIovecs :=
  match buffers with
  | [buffer] => do
    let length := min buffer.length maxRwCount
    unless AddressSpace.isUserRange buffer.address length do throw Errno.EFAULT
    return ⟨[⟨buffer.address, length⟩], length⟩
  | buffers => clampIovecs buffers 0 []

def iovecsAccessible (space : AddressSpace) (kernel : KernelData)
    (access : AddressSpace.Access) : List Iovec → Nat
  | [] => 0
  | buffer :: rest =>
    let accessible :=
      (space.readPrefix kernel.backing access buffer.address buffer.length).bytes.length
    if accessible < buffer.length then accessible
    else accessible + iovecsAccessible space kernel access rest

def checkIovecsAccess (access : AddressSpace.Access) : List Iovec → Nat → SysM Unit
  | [], _ => pure ()
  | _, 0 => pure ()
  | buffer :: rest, count => do
    let here := min count buffer.length
    checkUserAccess access buffer.address here
    checkIovecsAccess access rest (count - here)

def readIovecBytes (space : AddressSpace) (kernel : KernelData) :
    List Iovec → Nat → List UInt8
  | [], _ => []
  | _, 0 => []
  | buffer :: rest, count =>
    let here := min count buffer.length
    (space.readPrefix kernel.backing .read buffer.address here).bytes ++
      readIovecBytes space kernel rest (count - here)

def writeIovecBytes : KernelData → List Iovec → List UInt8 → Option KernelData
  | kernel, [], _ => some kernel
  | kernel, _, [] => some kernel
  | kernel, buffer :: rest, bytes => do
    let kernel ← kernel.copyToUser buffer.address (bytes.take buffer.length)
    writeIovecBytes kernel rest (bytes.drop buffer.length)

def advanceBuffers : List UserBuffer → Nat → List UserBuffer
  | [], _ => []
  | buffer :: rest, count =>
    if count < buffer.length then
      { address := buffer.address + count, length := buffer.length - count } :: rest
    else advanceBuffers rest (count - buffer.length)

def readBuffers (buffers : List UserBuffer) (count : Nat) (faultSegment : Option Nat := none) :
    SysM (Option (List UInt8)) := do
  let mut segment := 0
  let mut remaining := count
  let mut parts : List (List UInt8) := []
  for buffer in buffers do
    if remaining == 0 then break
    let length := min remaining buffer.length
    if length == 0 then continue
    checkUserAccess .read buffer.address length
    if faultSegment == some segment then return none
    let space ← getAddressSpace
    let backing := (← get).kernel.backing
    let some bytes := if AddressSpace.isUserRange buffer.address length then
        space.readBytes backing buffer.address length else none
      | break
    segment := segment + 1
    parts := bytes :: parts
    remaining := remaining - length
  if faultSegment.isSome then throw (.input .invalid)
  if remaining != 0 then return none
  return some parts.reverse.flatten

def scatterWithCount (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    SysM CopyEnd := do
  let mut remaining := bytes
  let mut leftToCopy := count
  for buffer in buffers do
    if remaining.isEmpty then break
    let length := min buffer.length remaining.length
    if length == 0 then continue
    let here := min leftToCopy length
    let ended ← writeUserBytesEnd (BitVec.ofNat 64 buffer.address)
      (remaining.take length) here (checkFullRange := true)
    if ended != .completed then return ended
    remaining := remaining.drop length
    leftToCopy := leftToCopy - here
  if !remaining.isEmpty then throw (.input .invalid)
  return .completed

structure ReadIovecTransferContext where
  space : AddressSpace
  file : FileId
  kind : FileKind
  iovecs : ImportedIovecs
  position : Nat

structure ReadIovecRegularContext (kernel : KernelData)
    (context : ReadIovecTransferContext) where
  size : Nat
  pages : Std.TreeMap Nat BackingStore.PageId compare
  regular : context.kind = .regular
  contentsPresent : kernel.fileSystem.contents.get? context.file = some (.known size pages)
  bound : Nat
  bound_eq : bound = transferBound context.iovecs.request (size - context.position)
    (iovecsAccessible context.space kernel .write context.iovecs.buffers)

structure ReadIovecTransferSuccess (kernel : KernelData)
    (context : ReadIovecTransferContext) where
  regular : ReadIovecRegularContext kernel context
  count : TransferCount regular.bound
    (context.iovecs.request = 0 ∨ regular.size ≤ context.position)

structure ReadIovecTransferStopped (kernel : KernelData)
    (context : ReadIovecTransferContext) where
  regular : ReadIovecRegularContext kernel context
  copied : BoundedCount regular.bound

def readIovecRegularContext? (kernel : KernelData)
    (context : ReadIovecTransferContext) :
    Option (ReadIovecRegularContext kernel context) :=
  match regular : context.kind with
  | .regular =>
    match present : kernel.fileSystem.contents.get? context.file with
    | some (.known size pages) =>
      let bound := transferBound context.iovecs.request (size - context.position)
        (iovecsAccessible context.space kernel .write context.iovecs.buffers)
      some { size, pages, regular, contentsPresent := present, bound, bound_eq := rfl }
    | some (.unknown _) | none => none
  | .directory | .symbolicLink _ | .device _ => none

def ReadIovecRegularContext.destinationFollowsSource {kernel : KernelData}
    {context : ReadIovecTransferContext} (regular : ReadIovecRegularContext kernel context) :
    Bool :=
  let readEnd := min (context.position + context.iovecs.request) regular.size
  context.iovecs.buffers.any fun buffer =>
    context.space.mappings.toList.any fun (page, mapping) =>
      match mapping.kind with
      | .sharedFile target _ =>
        target.file == context.file &&
          (shownFileBytes page target.index buffer.address buffer.length).any fun (shown, count) =>
            shown < readEnd && context.position < shown + count
      | _ => false

def ReadIovecRegularContext.checkDestination {kernel : KernelData}
    {context : ReadIovecTransferContext} (regular : ReadIovecRegularContext kernel context) :
    SysM Unit :=
  checkIovecsAccess .write context.iovecs.buffers
    (transferBound context.iovecs.request (regular.size - context.position)
      context.iovecs.request)

def readIovecTransferBytes (kernel : KernelData)
    {context : ReadIovecTransferContext}
    (regular : ReadIovecRegularContext kernel context) (count : Nat) : List UInt8 :=
  (FileContents.known regular.size regular.pages).read kernel.backing context.position count
    |>.getD []

structure WriteIovecTransferContext where
  space : AddressSpace
  limit : ResourceLimit
  file : FileId
  kind : FileKind
  openFile : OpenFile
  iovecs : ImportedIovecs
  position : Nat
  seals : FileSeals := .unknown
  maxBytes : Option MaxBytesBounds := none

structure WriteIovecKnownContext (kernel : KernelData)
    (context : WriteIovecTransferContext) where
  size : Nat
  pages : Std.TreeMap Nat BackingStore.PageId compare
  regular : context.kind = .regular
  contentsPresent : kernel.fileSystem.contents.get? context.file = some (.known size pages)

def WriteIovecKnownContext.effectivePosition {kernel : KernelData}
    {context : WriteIovecTransferContext} (known : WriteIovecKnownContext kernel context) : Nat :=
  if context.openFile.hasFlag OpenFlags.O_APPEND then known.size else context.position

structure WriteIovecRegularContext (kernel : KernelData)
    (context : WriteIovecTransferContext)
    extends WriteIovecKnownContext kernel context where
  limitPassed : ¬FileSizeExceeded context.limit
    toWriteIovecKnownContext.effectivePosition context.iovecs.request
  readablePrefix : Nat
  readablePrefix_eq :
    readablePrefix = iovecsAccessible context.space kernel .read context.iovecs.buffers
  bound : Nat
  bound_eq : let position := toWriteIovecKnownContext.effectivePosition
    bound = min context.iovecs.request (min maxRwCount
      (min (fileSizeAvailable context.limit position context.iovecs.request)
        (min (growSealAvailable context.seals size position
            (truncatedCount context.openFile context.maxBytes context.limit position
              context.iovecs.request))
          readablePrefix)))

structure WriteIovecTransferSuccess (kernel : KernelData)
    (context : WriteIovecTransferContext) where
  regular : WriteIovecRegularContext kernel context
  count : TransferCount regular.bound
    (context.iovecs.request = 0 ∨ regular.readablePrefix = 0)

structure WriteIovecTransferStopped (kernel : KernelData)
    (context : WriteIovecTransferContext) where
  regular : WriteIovecRegularContext kernel context
  error : WriteError
  progressAllowed : error.mayFollowProgress = true
  written : BoundedCount regular.bound

def writeIovecKnownContext? (kernel : KernelData)
    (context : WriteIovecTransferContext) :
    Option (WriteIovecKnownContext kernel context) :=
  match regular : context.kind with
  | .regular =>
    match present : kernel.fileSystem.contents.get? context.file with
    | some (.known size pages) =>
      some {
        size
        pages
        regular
        contentsPresent := present }
    | some (.unknown _) | none => none
  | .directory | .symbolicLink _ | .device _ => none

def WriteIovecKnownContext.sourceFollowsTarget {kernel : KernelData}
    {context : WriteIovecTransferContext} (known : WriteIovecKnownContext kernel context) :
    Bool :=
  let count := truncatedCount context.openFile context.maxBytes context.limit
    known.effectivePosition context.iovecs.request
  (context.iovecs.buffers.foldl (fun (follows, left) buffer =>
      let length := min left buffer.length
      (follows || sourceFollowsFile context.space context.file known.size known.effectivePosition
        count buffer.address length, left - length))
    (false, count)).1

def WriteIovecKnownContext.growSealStops {kernel : KernelData}
    {context : WriteIovecTransferContext} (known : WriteIovecKnownContext kernel context)
    (written : Nat) : Bool :=
  Files.growSealStops context.seals known.size known.effectivePosition
    (truncatedCount context.openFile context.maxBytes context.limit known.effectivePosition
      context.iovecs.request) written

def WriteError.allowedAfterIovecs {kernel : KernelData} {context : WriteIovecTransferContext}
    (failure : WriteError) (metadata : FileMetadata)
    (known : Option (WriteIovecKnownContext kernel context)) (written : Nat) : Bool :=
  failure.allowedFor metadata &&
    (failure != .sealDenied || known.any (·.growSealStops written)) &&
    (failure != .fileTooLarge || ceilingMayRefuse metadata.maxBytes.toOption
      (writePosition? kernel context.file context.openFile context.position))

def WriteIovecKnownContext.refusal? {kernel : KernelData} {context : WriteIovecTransferContext}
    (known : WriteIovecKnownContext kernel context) (metadata : FileMetadata)
    (credentials : Credentials) : SysM (Option (BitVec 64)) :=
  writeRefusal? kernel "writev" metadata credentials context.file context.openFile context.limit
    context.seals known.size known.effectivePosition context.iovecs.request
    known.sourceFollowsTarget (checkIovecsAccess .read context.iovecs.buffers)

def writeIovecRegularContext? (kernel : KernelData)
    (context : WriteIovecTransferContext)
    (known : WriteIovecKnownContext kernel context) :
    Option (WriteIovecRegularContext kernel context) :=
  if exceeded : FileSizeExceeded context.limit known.effectivePosition context.iovecs.request then
    none
  else
    let readablePrefix := iovecsAccessible context.space kernel .read context.iovecs.buffers
    let bound := min context.iovecs.request (min maxRwCount
      (min (fileSizeAvailable context.limit known.effectivePosition context.iovecs.request)
        (min (growSealAvailable context.seals known.size known.effectivePosition
            (truncatedCount context.openFile context.maxBytes context.limit known.effectivePosition
              context.iovecs.request))
          readablePrefix)))
    some { known with
      limitPassed := exceeded, readablePrefix, readablePrefix_eq := rfl, bound, bound_eq := rfl }

def writeIovecTransferBytes (kernel : KernelData)
    (context : WriteIovecTransferContext) (count : Nat) : List UInt8 :=
  readIovecBytes context.space kernel context.iovecs.buffers count

inductive IovecImport where
  | failed (error : Errno)
  | empty
  | imported (iovecs : ImportedIovecs)

def importUserIovecs (vector : BitVec 64) (count : Nat) : SysM IovecImport := do
  if maxIovCount < count then return .failed Errno.EINVAL
  if count = 0 then return .empty
  match ← IovecAllocationChoice.read count with
  | .outOfMemory _ => return .failed Errno.ENOMEM
  | .available =>
    match ← copyIovecs vector.toNat count with
    | .error error => return .failed error
    | .ok copied =>
      match importIovecs copied with
      | .error error => return .failed error
      | .ok iovecs => return if iovecs.request = 0 then .empty else .imported iovecs

end LinuxUser.Syscalls.Files
