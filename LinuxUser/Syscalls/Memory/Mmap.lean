import LinuxUser.Memory.FileMapping
import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Limits
import LinuxUser.Syscalls.Files.FileInode
import LinuxUser.Syscalls.Memory.Operations
import LinuxUser.Syscalls.Files.FileOperations
import LinuxUser.Driver.Memory

namespace LinuxUser.Syscalls.Memory.Mmap

def number : BitVec 64 := 9

structure Arguments where
  addressHint : BitVec 64
  length : BitVec 64
  protection : BitVec 64
  flags : BitVec 64
  descriptor : BitVec 64
  offset : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments where
  addressHint := raw.arg1
  length := raw.arg2
  protection := raw.arg3
  flags := raw.arg4
  descriptor := raw.arg5
  offset := raw.arg6

namespace Arguments

def MAP_SHARED : BitVec 64 := 0x1
def MAP_PRIVATE : BitVec 64 := 0x2
def MAP_SHARED_VALIDATE : BitVec 64 := 0x3
def MAP_TYPE : BitVec 64 := 0xf
def MAP_FIXED : BitVec 64 := 0x10
def MAP_ANONYMOUS : BitVec 64 := 0x20
def MAP_32BIT : BitVec 64 := 0x40
def MAP_ABOVE4G : BitVec 64 := 0x80
def MAP_GROWSDOWN : BitVec 64 := 0x100
def MAP_LOCKED : BitVec 64 := 0x2000
def MAP_NORESERVE : BitVec 64 := 0x4000
def MAP_POPULATE : BitVec 64 := 0x8000
def MAP_NONBLOCK : BitVec 64 := 0x10000
def MAP_HUGETLB : BitVec 64 := 0x40000
def MAP_SYNC : BitVec 64 := 0x80000
def MAP_FIXED_NOREPLACE : BitVec 64 := 0x100000
def MAP_DROPPABLE : BitVec 64 := 0x8

def unmodeledFlags : BitVec 64 :=
  MAP_ABOVE4G ||| MAP_LOCKED ||| MAP_HUGETLB ||| MAP_SYNC

def hasFlag (arguments : Arguments) (flag : BitVec 64) : Bool :=
  arguments.flags &&& flag != 0

def fixed (arguments : Arguments) : Bool :=
  arguments.hasFlag MAP_FIXED || arguments.hasFlag MAP_FIXED_NOREPLACE

def replaces (arguments : Arguments) : Bool :=
  arguments.hasFlag MAP_FIXED && !arguments.hasFlag MAP_FIXED_NOREPLACE

def mappingType (arguments : Arguments) : BitVec 64 :=
  arguments.flags &&& MAP_TYPE

def permissions (arguments : Arguments) : AddressSpace.Permissions :=
  protectionPermissions arguments.protection

def addressLimit (arguments : Arguments) : Nat :=
  if arguments.hasFlag MAP_32BIT && !arguments.fixed then 2 ^ 31 else Range.taskSize

def Candidate (arguments : Arguments) (space : AddressSpace) (floor address : Nat) : Prop :=
  if arguments.fixed then address = arguments.addressHint.toNat
  else if 0 < Range.byteLength arguments.length ∧
      Range.byteLength arguments.length ≤ arguments.addressLimit then
    floor ≤ address ∧ address % BackingStore.pageSize = 0 ∧
    address + Range.byteLength arguments.length ≤ arguments.addressLimit ∧
    space.Unmapped (address / BackingStore.pageSize) (Range.pageCount arguments.length)
  else True

instance (arguments : Arguments) (space : AddressSpace) (floor address : Nat) :
    Decidable (arguments.Candidate space floor address) := by
  unfold Candidate
  infer_instance

def fixedAddressError? (arguments : Arguments) (address : Nat) : Option Errno :=
  if arguments.fixed then
    if encodes : 0 < 2 ^ 64 - address ∧ 2 ^ 64 - address ≤ Errno.MAX_ERRNO then
      some ⟨2 ^ 64 - address, encodes⟩
    else none
  else none

end Arguments

def validatePlacement (space : AddressSpace) (capFloor : Nat) (arguments : Arguments) (address : Nat)
    (keepsFixedAddress : Bool := true) : Option Errno :=
  if arguments.length == 0 then some Errno.EINVAL
  else if Range.byteLength arguments.length > arguments.addressLimit then some Errno.ENOMEM
  else if let some error := (arguments.fixedAddressError? address).filter fun _ => keepsFixedAddress
  then some error
  else if address + Range.byteLength arguments.length > Range.taskSize then some Errno.ENOMEM
  else if address % BackingStore.pageSize != 0 then some Errno.EINVAL
  else if address < capFloor then some Errno.EPERM
  else if arguments.hasFlag Arguments.MAP_FIXED_NOREPLACE &&
      !decide (space.Unmapped (address / BackingStore.pageSize) (Range.pageCount arguments.length)) then
    some Errno.EEXIST
  else none

inductive Form where
  | anonymousPrivate
  | anonymousShared
  | filePrivate (waits : Bool := true) (preUnmapRefused : Bool := false)
  | fileShared (waits : Bool := true) (preUnmapRefused : Bool := false)
  | driver

def Form.failureErrnos? : Form → Option (List Errno)
  | .anonymousPrivate =>
    some [Errno.ENOMEM, Errno.EINVAL, Errno.EPERM, Errno.EACCES]
  | .anonymousShared | .filePrivate _ _ | .fileShared _ _ | .driver => none

def Form.failureErrnosAfterUnmap? : Form → Option (List Errno)
  | .anonymousPrivate => some [Errno.ENOMEM]
  | .anonymousShared | .filePrivate _ _ | .fileShared _ _ | .driver => none

def listedOrNotYet (listed : Option (List Errno)) (error : Errno) : Bool :=
  match listed with
  | some errnos => errnos.contains error
  | none => Errno.notListedYet error

def Form.ofAnonymous (arguments : Arguments) : Form :=
  if arguments.mappingType == Arguments.MAP_PRIVATE then .anonymousPrivate else .anonymousShared

def Form.ofFile (arguments : Arguments) (waits : Bool := true)
    (preUnmapRefused : Bool := false) : Form :=
  if arguments.mappingType == Arguments.MAP_PRIVATE then .filePrivate waits preUnmapRefused
  else .fileShared waits preUnmapRefused

def Form.admitsRestart (form : Form) (arguments : Arguments) (error : Errno) : Bool :=
  match form with
  | .filePrivate false _ | .fileShared false _ =>
    !Errno.restartCodes.contains error ||
      (arguments.length != 0 && Range.byteLength arguments.length ≤ arguments.addressLimit &&
        arguments.fixedAddressError? arguments.addressHint.toNat == some error)
  | _ => true

def Form.preUnmapRefused : Form → Bool
  | .filePrivate _ refused | .fileShared _ refused => refused
  | _ => false

def Form.mayFailWith (form : Form) (arguments : Arguments) (error : Errno) : Bool :=
  (form.admitsRestart arguments error && listedOrNotYet form.failureErrnos? error) ||
    arguments.offset.toNat % BackingStore.pageSize != 0

def Form.mayFailAfterUnmapWith (form : Form) (space : AddressSpace) (arguments : Arguments)
    (error : Errno) : Bool :=
  form.preUnmapRefused ||
    (form.admitsRestart arguments error && listedOrNotYet form.failureErrnosAfterUnmap? error) ||
    arguments.offset.toNat % BackingStore.pageSize != 0 ||
    (validatePlacement space 0 arguments arguments.addressHint.toNat).isSome

inductive Choice (space : AddressSpace) (floor : Nat) (arguments : Arguments) (form : Form) where
  | allocated (address : { address : Nat // arguments.Candidate space floor address })
  | failed (error : Errno) (allowed : form.mayFailWith arguments error = true)
  | failedAfterUnmap (error : Errno) (replaces : arguments.replaces = true)
      (allowed : form.mayFailAfterUnmapWith space arguments error = true)

def Choice.toAnswers {space : AddressSpace} {floor : Nat} {arguments : Arguments} {form : Form}
    (choice : Choice space floor arguments form) : List Answer :=
  match choice with
  | .allocated address => [.value address.val]
  | .failed error _ => if arguments.replaces then [.error error, .flag false] else [.error error]
  | .failedAfterUnmap error _ _ => [.error error, .flag true]

def Choice.read (space : AddressSpace) (floor : Nat) (arguments : Arguments) (form : Form) :
    SysM (Choice space floor arguments form) := do
  match ← readAnswer with
  | .value address =>
    if candidate : arguments.Candidate space floor address then return .allocated ⟨address, candidate⟩
    else throw (.input .invalid)
  | .error error =>
    if replaces : arguments.replaces = true then
      match ← readAnswer with
      | .flag false =>
        if allowed : form.mayFailWith arguments error = true then return .failed error allowed
        else throw (.input .invalid)
      | .flag true =>
        if allowed : form.mayFailAfterUnmapWith space arguments error = true then
          return .failedAfterUnmap error replaces allowed
        else throw (.input .invalid)
      | _ => throw (.input .invalid)
    else
      if allowed : form.mayFailWith arguments error = true then return .failed error allowed
      else throw (.input .invalid)
  | _ => throw (.input .invalid)

def supported (arguments : Arguments) : Bool :=
  arguments.hasFlag Arguments.MAP_ANONYMOUS &&
  arguments.flags &&& (Arguments.unmodeledFlags ||| Arguments.MAP_GROWSDOWN) == 0 &&
  arguments.mappingType != Arguments.MAP_DROPPABLE

def growsDownSupported (arguments : Arguments) : Bool :=
  arguments.hasFlag Arguments.MAP_ANONYMOUS && arguments.hasFlag Arguments.MAP_GROWSDOWN &&
  arguments.flags &&& Arguments.unmodeledFlags == 0 &&
  arguments.mappingType != Arguments.MAP_DROPPABLE

def validate (space : AddressSpace) (capFloor : Nat) (arguments : Arguments) (address : Nat) :
    Option Errno :=
  match validatePlacement space capFloor arguments address with
  | some error => some error
  | none =>
    if arguments.mappingType != Arguments.MAP_PRIVATE &&
        arguments.mappingType != Arguments.MAP_SHARED then some Errno.EINVAL
    else if arguments.mappingType == Arguments.MAP_SHARED &&
        arguments.hasFlag Arguments.MAP_GROWSDOWN then some Errno.EINVAL
    else none

def Choice.resolve {α : Type} {space : AddressSpace} {floor : Nat} {arguments : Arguments}
    {form : Form} (kernel : KernelData) (spaceId : AddressSpaceId) (check : Nat → Option Errno)
    (fails : Effect → α) (selects : Nat → α) (choice : Choice space floor arguments form) : α :=
  match choice with
  | .failed error _ =>
    let changed := if arguments.replaces && (check arguments.addressHint.toNat).isNone then
        kernel.modifySpace spaceId (·.splitRange (arguments.addressHint.toNat / BackingStore.pageSize)
          (Range.pageCount arguments.length))
      else kernel
    fails (.returning error.result changed)
  | .allocated address =>
    match check address.val with
    | some error => fails (.returning error.result kernel)
    | none => selects address.val
  | .failedAfterUnmap error _ _ =>
    match check arguments.addressHint.toNat with
    | some invalid => fails (.returning invalid.result kernel)
    | none => fails (.returning error.result (kernel.unmapPages spaceId
        (arguments.addressHint.toNat / BackingStore.pageSize) (Range.pageCount arguments.length)))

def install (kernel : KernelData) (spaceId : AddressSpaceId) (arguments : Arguments) (address : Nat) : Effect :=
  .returning (BitVec.ofNat 64 address)
    (kernel.mapFreshPages spaceId (address / BackingStore.pageSize) (Range.pageCount arguments.length)
      arguments.permissions
      (if arguments.mappingType == Arguments.MAP_SHARED then .sharedAnonymous else .privateAnonymous)
      (arguments.hasFlag Arguments.MAP_GROWSDOWN))

def effect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments)
    (choice : Choice space kernel.placementFloor arguments (Form.ofAnonymous arguments)) : Effect :=
  if arguments.offset.toNat % BackingStore.pageSize != 0 then
    .returning Errno.EINVAL.result kernel
  else choice.resolve kernel spaceId (validate space kernel.capMmapFloor arguments) (fun failure => failure)
    (install kernel spaceId arguments)

inductive Source where
  | badDescriptor
  | file (file : FileId) (metadata : FileMetadata) (openFile : OpenFile)

def Source.resolve (kernel : KernelData) (table : FileTable) (arguments : Arguments) :
    SysM Source := do
  let some descriptor ← Files.descriptorContext? kernel table (arguments.descriptor.toNat % 2 ^ 32)
    | return .badDescriptor
  if descriptor.openFile.hasFlag Files.OpenFlags.O_PATH then return .badDescriptor
  match Files.FileOperations.mmapRoute descriptor with
  | .file target =>
    let some metadata := kernel.fileSystem.metadata.get? target
      | throw (.gap "mmap file metadata is unknown")
    match metadata.kind with
    | .symbolicLink _ => throw (.gap "mmap of a symbolic link")
    | .device _ => Files.deviceNodeGap "mmap"
    | .directory => return .file target metadata descriptor.openFile
    | .regular =>
      match kernel.fileSystem.contents.get? target with
      | some (.known _ _) => return .file target metadata descriptor.openFile
      | _ => throw (.gap "mmap of a file whose contents are unknown")
  | .method _ => throw (.gap "mmap of a descriptor outside the file model")
  | .gap reason => throw (.gap reason)

def chargeGap? (kernel : KernelData) (file : FileId) : Option String :=
  match kernel.fileSystem.metadata.get? file with
  | some metadata =>
    if metadata.fileSystemType.any (!·.properties.chargesPagesOnFault) then none
    else match kernel.overcommit.requireExcept .mmapShmemOvercommit with
      | .ok mode =>
        if mode.pageChargeSucceeds then none
        else some ("mmap of a file that may be shmem under vm.overcommit_memory 2, where a " ++
          "first touch of a hole can give SIGBUS")
      | .error fact => some fact.reason
  | none => none

def noExecGap : String := "mmap PROT_EXEC of a file on a noexec mount"

def hugetlbfsGap : String :=
  "mmap of a file that is on hugetlbfs, or may be: its filesystem type is unrecorded"

def fileSupported (arguments : Arguments) : Bool :=
  let unmodeled := if arguments.mappingType == Arguments.MAP_SHARED then
      Arguments.unmodeledFlags &&& ~~~Arguments.MAP_SYNC
    else Arguments.unmodeledFlags
  !arguments.hasFlag Arguments.MAP_ANONYMOUS && !arguments.hasFlag Arguments.MAP_GROWSDOWN &&
    arguments.flags &&& unmodeled == 0

def syncRefused (kernel : KernelData) (file : FileId) (arguments : Arguments) : Bool :=
  arguments.hasFlag Arguments.MAP_SYNC &&
    (kernel.fileSystem.metadata.get? file).any fun metadata =>
      (Files.implementationOf metadata).any (·.refusesMapSyncWithoutDax) &&
        metadata.dax == some false

def sharesFile (arguments : Arguments) : Bool :=
  arguments.mappingType == Arguments.MAP_SHARED || arguments.mappingType == Arguments.MAP_SHARED_VALIDATE

def legacyFlags : BitVec 64 :=
  let MAP_DENYWRITE : BitVec 64 := 0x800
  let MAP_EXECUTABLE : BitVec 64 := 0x1000
  let MAP_STACK : BitVec 64 := 0x20000
  let MAP_UNINITIALIZED : BitVec 64 := 0x4000000
  let MAP_HUGE_2MB : BitVec 64 := 21 <<< 26
  let MAP_HUGE_1GB : BitVec 64 := 30 <<< 26
  Arguments.MAP_SHARED ||| Arguments.MAP_PRIVATE ||| Arguments.MAP_FIXED |||
    Arguments.MAP_ANONYMOUS ||| MAP_DENYWRITE ||| MAP_EXECUTABLE ||| MAP_UNINITIALIZED |||
    Arguments.MAP_GROWSDOWN ||| Arguments.MAP_LOCKED ||| Arguments.MAP_NORESERVE |||
    Arguments.MAP_POPULATE ||| Arguments.MAP_NONBLOCK ||| MAP_STACK ||| Arguments.MAP_HUGETLB |||
    Arguments.MAP_32BIT ||| Arguments.MAP_ABOVE4G ||| MAP_HUGE_2MB ||| MAP_HUGE_1GB

def populates (arguments : Arguments) : Bool :=
  arguments.hasFlag Arguments.MAP_POPULATE && !arguments.hasFlag Arguments.MAP_NONBLOCK

def populatesCopies (arguments : Arguments) : Bool :=
  populates arguments && arguments.permissions.write && !sharesFile arguments

def pagesWithinFile (kernel : KernelData) (file : FileId) (arguments : Arguments) : Nat :=
  match kernel.fileSystem.contents.get? file with
  | some (.known size _) =>
    min (Range.pageCount arguments.length)
      (BackingStore.pageCount size - arguments.offset.toNat / BackingStore.pageSize)
  | _ => 0

def PopulatedCount (limit : Nat) := { pages : Nat // pages ≤ limit }

def PopulatedCount.read (arguments : Arguments) (limit : Nat) :
    SysM (PopulatedCount limit) := do
  if !populatesCopies arguments then return ⟨0, Nat.zero_le limit⟩
  match ← readAnswer with
  | .value pages =>
    if within : pages ≤ limit then return ⟨pages, within⟩ else throw (.input .invalid)
  | _ => throw (.input .invalid)

def PopulatedCount.toAnswers {limit : Nat} (arguments : Arguments)
    (populated : PopulatedCount limit) : List Answer :=
  if populatesCopies arguments then [.value populated.val] else []

def maxMappedSize (metadata : FileMetadata) : Nat :=
  if metadata.kind = .regular then Files.maxFileOffset else 2 ^ 64 - 1

def sharedMayWrite (metadata : FileMetadata) (openFile : OpenFile) : Bool :=
  (OpenFile.writable? openFile).isSome && !metadata.seals.writeSealed

def validateFile (space : AddressSpace) (capFloor : Nat) (arguments : Arguments) (address : Nat)
    (metadata : FileMetadata) (openFile : OpenFile) : Option Errno :=
  let writable := (OpenFile.writable? openFile).isSome
  match validatePlacement space capFloor arguments address
      (metadata.fileSystemType.any (·.properties.keepsFixedAddress)) with
  | some error => some error
  | none =>
    if Range.fileMapOverflows (maxMappedSize metadata) arguments.offset.toNat
        (Range.byteLength arguments.length) then
      some Errno.EOVERFLOW
    else if arguments.mappingType != Arguments.MAP_PRIVATE && !sharesFile arguments then
      some Errno.EINVAL
    else if arguments.mappingType == Arguments.MAP_SHARED_VALIDATE &&
        arguments.flags &&& ~~~legacyFlags != 0 then some Errno.EOPNOTSUPP
    else if sharesFile arguments && arguments.permissions.write && !writable then
      some Errno.EACCES
    else if sharesFile arguments && metadata.appendOnly && writable then some Errno.EACCES
    else if openFile.status.toNat % 4 != 0 && openFile.status.toNat % 4 != 2 then
      some Errno.EACCES
    else if metadata.kind != .regular then some Errno.ENODEV
    else if sharesFile arguments && writable && metadata.seals.writeSealed &&
        arguments.permissions.write then some Errno.EPERM
    else none

def fileKind (arguments : Arguments) (mayWrite : Bool) (page : AddressSpace.FilePage) :
    AddressSpace.BackingKind :=
  if sharesFile arguments then .sharedFile page mayWrite else .privateFile page

def mapFilePages (kernel : KernelData) (spaceId : AddressSpaceId) (arguments : Arguments)
    (file : FileId) (address : Nat) (mayWrite : Bool)
    (populated : PopulatedCount (pagesWithinFile kernel file arguments)) : KernelData :=
  let pages := Range.pageCount arguments.length
  let first := arguments.offset.toNat / BackingStore.pageSize
  let region : AddressSpace.Region := {
    pageCount := pages, permissions := arguments.permissions
    kind := fileKind arguments mayWrite { file, index := first } }
  let kernel := kernel.modifySpace spaceId fun space =>
    space.mapRegion (address / BackingStore.pageSize) region (fun _ => { backing := none })
  let kernel := kernel.syncFile file
  kernel.copyFilePages spaceId address (populated.val * BackingStore.pageSize)

def Source.waits : Source → Bool
  | .file _ metadata _ =>
    !(metadata.kind == .regular &&
      (metadata.fileSystemType == some .tmpfs || metadata.fileSystemType == some .devtmpfs))
  | .badDescriptor => true

def Source.preUnmapRefused (source : Source) (space : AddressSpace) (capFloor : Nat)
    (arguments : Arguments) : Bool :=
  match source with
  | .file _ metadata openFile =>
    arguments.replaces &&
      (validateFile space capFloor arguments arguments.addressHint.toNat metadata openFile).isSome
  | .badDescriptor => true

def selectFile (kernel : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (arguments : Arguments) (source : Source)
    (choice : Choice space kernel.placementFloor arguments
      (Form.ofFile arguments source.waits (source.preUnmapRefused space kernel.capMmapFloor arguments))) :
    Except Effect (FileId × Nat × Bool) :=
  match source with
  | .badDescriptor => .error (.returning Errno.EBADF.result kernel)
  | .file file metadata openFile =>
    choice.resolve kernel spaceId (validateFile space kernel.capMmapFloor arguments · metadata openFile)
      .error (fun address => .ok (file, address, sharedMayWrite metadata openFile))

def installFile (kernel : KernelData) (spaceId : AddressSpaceId) (arguments : Arguments)
    (file : FileId) (address : Nat) (mayWrite : Bool)
    (populated : PopulatedCount (pagesWithinFile kernel file arguments)) : Effect :=
  .returning (BitVec.ofNat 64 address)
    (mapFilePages kernel spaceId arguments file address mayWrite populated)

def executeFile (arguments : Arguments) : SysM (BitVec 64) := do
  if !fileSupported arguments then throw .unsupported
  let task ← getCurrentTask
  let space ← getAddressSpace
  let table ← getFileTable
  let kernel := (← get).kernel
  if arguments.offset.toNat % BackingStore.pageSize != 0 then
    let _ ← Choice.read space kernel.placementFloor arguments (Form.ofFile arguments)
    return ← applyEffect (.returning Errno.EINVAL.result kernel)
  let source ← Source.resolve kernel table arguments
  if let .file file metadata _ := source then
    if metadata.noExecMount && arguments.permissions.execute then
      throw (.gap noExecGap)
    if arguments.replaces && metadata.kind == .regular && kernel.fileSystem.mayBeOnHugetlbfs file then
      throw (.gap hugetlbfsGap)
  let choice ← Choice.read space kernel.placementFloor arguments
    (Form.ofFile arguments source.waits (source.preUnmapRefused space kernel.capMmapFloor arguments))
  if let .file file metadata _ := source then
    if choice matches .allocated _ && metadata.kind == .regular &&
        kernel.fileSystem.mayBeOnHugetlbfs file then
      throw (.gap hugetlbfsGap)
  match selectFile kernel task.space space arguments source choice with
  | .error failure => applyEffect failure
  | .ok (file, address, mayWrite) =>
    if syncRefused kernel file arguments then throw (.input .invalid)
    if let some reason := chargeGap? kernel file then throw (.gap reason)
    let populated ← PopulatedCount.read arguments (pagesWithinFile kernel file arguments)
    applyEffect (installFile kernel task.space arguments file address mayWrite populated)

def installDriverMapping (kernel : KernelData) (spaceId : AddressSpaceId)
    (mapping : DriverMapping) (arguments : Arguments) (address : Nat) : Effect :=
  let kernel := kernel.modifySpace spaceId fun space =>
    space.mapRegion (address / BackingStore.pageSize)
      { pageCount := Range.pageCount arguments.length, permissions := arguments.permissions
        kind := .other }
      fun offset => { backing := some (mapping.pages offset) }
  .returning (BitVec.ofNat 64 address) kernel

def driverMaxMappedSize : Nat := 2 ^ 64 - 1

def validateDriverFile (space : AddressSpace) (capFloor : Nat) (noExec appendOnly : Bool)
    (openFile : OpenFile) (arguments : Arguments) (address : Nat) : Option Errno :=
  match validatePlacement space capFloor arguments address with
  | some error => some error
  | none =>
    if arguments.offset.toNat / BackingStore.pageSize >
        (driverMaxMappedSize - Range.byteLength arguments.length) / BackingStore.pageSize then
      some Errno.EOVERFLOW
    else if arguments.mappingType != Arguments.MAP_PRIVATE && !sharesFile arguments then
      some Errno.EINVAL
    else if arguments.mappingType == Arguments.MAP_SHARED_VALIDATE &&
        arguments.flags &&& ~~~legacyFlags != 0 then some Errno.EOPNOTSUPP
    else if sharesFile arguments && arguments.permissions.write &&
        (OpenFile.writable? openFile).isNone then some Errno.EACCES
    else if sharesFile arguments && appendOnly && (OpenFile.writable? openFile).isSome then
      some Errno.EACCES
    else if (OpenFile.readable? openFile).isNone then some Errno.EACCES
    else if noExec && arguments.permissions.execute then some Errno.EPERM
    else none

def executeDriverMapping (arguments : Arguments) (openFile : OpenFile) (noExec : Bool)
    (mapping : DriverMapping) : SysM (BitVec 64) := do
  if !fileSupported arguments then throw .unsupported
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  let choice ← Choice.read space kernel.placementFloor arguments .driver
  if arguments.offset.toNat % BackingStore.pageSize != 0 then
    return ← applyEffect (.returning Errno.EINVAL.result kernel)
  match choice.resolve kernel task.space
      (validateDriverFile space kernel.capMmapFloor noExec (appendOnly := false) openFile arguments)
      Except.error Except.ok with
  | .error failure => applyEffect failure
  | .ok address =>
    if let some reason := mapping.shapeGap? then throw (.gap reason)
    applyEffect (installDriverMapping kernel task.space mapping arguments address)

def executeDriverWithoutMmap {kernel : KernelData} {table : FileTable} (arguments : Arguments)
    (descriptor : Files.DescriptorContext kernel table) :
    SysM (BitVec 64) := do
  if !fileSupported arguments then throw .unsupported
  let task ← getCurrentTask
  let space ← getAddressSpace
  let choice ← Choice.read space kernel.placementFloor arguments .driver
  if arguments.offset.toNat % BackingStore.pageSize != 0 then
    return ← applyEffect (.returning Errno.EINVAL.result kernel)
  let check (address : Nat) : Option Errno :=
    some ((validateDriverFile space kernel.capMmapFloor (Files.FileInode.pathNoExec kernel descriptor)
      (Files.FileInode.appendOnly kernel descriptor) descriptor.openFile arguments address).getD
        Errno.ENODEV)
  applyEffect (choice.resolve kernel task.space check id fun _ => .returning Errno.ENODEV.result kernel)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let task ← getCurrentTask
  let kernel := (← get).kernel
  if arguments.replaces && kernel.driverProtects task.space arguments.addressHint.toNat
      (Range.byteLength arguments.length) then
    throw (.gap "mmap replacement of a KVM APIC-access page")
  if !arguments.hasFlag Arguments.MAP_ANONYMOUS then
    let table ← getFileTable
    if let some descriptor ← Files.descriptorContext? kernel table
        (arguments.descriptor.toNat % 2 ^ 32) then
      if let .method map := Files.FileOperations.mmapRoute descriptor then
        if !descriptor.openFile.hasFlag Files.OpenFlags.O_PATH then
          let request : MappingRequest := {
            offset := arguments.offset.toNat, length := arguments.length.toNat
            sharedOnly := arguments.mappingType == Arguments.MAP_SHARED &&
              arguments.flags &&& ~~~Arguments.MAP_SHARED == 0 }
          let noExec := Files.FileInode.pathNoExec kernel descriptor
          match ← map request with
          | some mapping => return ← executeDriverMapping arguments descriptor.openFile noExec mapping
          | none => return ← executeDriverWithoutMmap arguments descriptor
  if !supported arguments then
    if !growsDownSupported arguments then return ← executeFile arguments
  let space ← getAddressSpace
  let kernel := (← get).kernel
  let choice ← Choice.read space kernel.placementFloor arguments (Form.ofAnonymous arguments)
  applyEffect (effect kernel task.space space arguments choice)

end LinuxUser.Syscalls.Memory.Mmap
