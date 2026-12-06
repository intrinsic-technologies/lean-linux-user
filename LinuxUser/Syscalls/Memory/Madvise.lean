import LinuxUser.Syscalls.Memory.Operations
import LinuxUser.Syscalls.Files.Fallocate
import LinuxUser.Driver.Memory

namespace LinuxUser.Syscalls.Memory.Madvise

def number : BitVec 64 := 28

structure Arguments where
  address : BitVec 64
  length : BitVec 64
  advice : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2, raw.arg3.setWidth 32⟩

def MADV_WILLNEED : Nat := 3
def MADV_DONTNEED : Nat := 4
def MADV_FREE : Nat := 8
def MADV_REMOVE : Nat := 9
def MADV_MERGEABLE : Nat := 12
def MADV_NOHUGEPAGE : Nat := 15
def MADV_DODUMP : Nat := 17
def MADV_WIPEONFORK : Nat := 18
def MADV_POPULATE_READ : Nat := 22
def MADV_POPULATE_WRITE : Nat := 23
def MADV_DONTNEED_LOCKED : Nat := 24

def supportedAdvice (arguments : Arguments) : Bool :=
  arguments.advice.toNat ≤ MADV_DONTNEED ||
    (MADV_MERGEABLE ≤ arguments.advice.toNat && arguments.advice.toNat ≤ MADV_DODUMP) ||
    [MADV_FREE, MADV_REMOVE, MADV_WIPEONFORK, MADV_POPULATE_READ, MADV_POPULATE_WRITE,
      MADV_DONTNEED_LOCKED].contains arguments.advice.toNat

def known (advice : BitVec 32) : Bool :=
  [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    100, 101, 102, 103].contains advice.toNat

def validate (arguments : Arguments) : Option Errno :=
  if !known arguments.advice || arguments.address.toNat % BackingStore.pageSize != 0 ||
      arguments.address.toNat + Range.byteLength arguments.length ≥ 2 ^ 64 then some Errno.EINVAL
  else none

def Arguments.populates (arguments : Arguments) : Bool :=
  arguments.advice.toNat == MADV_POPULATE_READ || arguments.advice.toNat == MADV_POPULATE_WRITE

def Arguments.discards (arguments : Arguments) : Bool :=
  arguments.advice.toNat == MADV_DONTNEED || arguments.advice.toNat == MADV_DONTNEED_LOCKED

def Arguments.setsVmaFlags (arguments : Arguments) : Bool :=
  arguments.advice.toNat < MADV_WILLNEED ||
    (MADV_MERGEABLE ≤ arguments.advice.toNat && arguments.advice.toNat ≤ MADV_DODUMP) ||
    arguments.advice.toNat == MADV_WIPEONFORK

def pagesIn (space : AddressSpace) (arguments : Arguments) : List (Nat × AddressSpace.Mapping) :=
  let first := arguments.address.toNat / BackingStore.pageSize
  let count := Range.pageCount arguments.length
  space.mappings.toList.filter fun (page, _) => first ≤ page && page < first + count

def pageRefusal (kernel : KernelData) (arguments : Arguments) (mapping : AddressSpace.Mapping) :
    Option Errno :=
  if arguments.populates then
    let write := arguments.advice.toNat == MADV_POPULATE_WRITE
    if !(if write then mapping.permissions.write else mapping.permissions.read) then
      some Errno.EINVAL
    else if mapping.pastEnd then some Errno.EFAULT
    else none
  else if arguments.advice.toNat == MADV_REMOVE then
    match mapping.kind with
    | .privateAnonymous | .elfImage | .other => some Errno.EINVAL
    | .privateFile _ | .sharedFile _ false => some Errno.EACCES
    | .sharedAnonymous => none
    | .sharedFile page true =>
      match kernel.fileSystem.metadata.get? page.file with
      | some metadata =>
        Files.Fallocate.punchRefusal metadata (page.index * 4096) 4096
      | none => some Errno.EINVAL
  else if arguments.advice.toNat == MADV_WIPEONFORK then
    if mapping.kind == .privateAnonymous then none else some Errno.EINVAL
  else none

def stop (kernel : KernelData) (space : AddressSpace) (arguments : Arguments) :
    Option (Nat × Errno) :=
  let first := arguments.address.toNat / BackingStore.pageSize
  if arguments.populates then
    let mapped := mappedPrefix space first (Range.pageCount arguments.length)
    let refused := (pagesIn space arguments).find? fun (page, mapping) =>
      page < first + mapped && (pageRefusal kernel arguments mapping).isSome
    match refused with
    | some (page, mapping) => (pageRefusal kernel arguments mapping).map (page - first, ·)
    | none =>
      if mapped < Range.pageCount arguments.length then some (mapped, Errno.ENOMEM) else none
  else if arguments.advice.toNat == MADV_REMOVE || arguments.advice.toNat == MADV_WIPEONFORK then
    (pagesIn space arguments).findSome? fun (page, mapping) =>
      (pageRefusal kernel arguments mapping).map (page - first, ·)
  else if arguments.advice.toNat == MADV_FREE then
    (pagesIn space arguments).head?.map fun (page, _) => (page - first, Errno.EINVAL)
  else none

def stopsPastEnd (kernel : KernelData) (space : AddressSpace) (arguments : Arguments) : Bool :=
  arguments.populates &&
    match stop kernel space arguments with
    | some (pages, error) =>
      error == Errno.EFAULT &&
        (space.mapping? (arguments.address.toNat / BackingStore.pageSize + pages)).any
          kernel.pastEndMayBeMapped
    | none => false

def limit (kernel : KernelData) (space : AddressSpace) (arguments : Arguments) : Nat :=
  match stop kernel space arguments with
  | some (pages, _) => pages
  | none => Range.pageCount arguments.length

def punchContext (kernel : KernelData) (page : AddressSpace.FilePage) :
    Option Files.Fallocate.Context := do
  let metadata ← kernel.fileSystem.metadata.get? page.file
  let fileSystem ← (Files.checkedImplementation "madvise" metadata).toOption
  let task ← kernel.currentTask?
  return {
    file := page.file, metadata, fileSystem, offset := page.index * 4096, length := 4096
    credentials := task.credentials, lateError := none }

def apply (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments) (pages : Nat) : KernelData :=
  let first := arguments.address.toNat / BackingStore.pageSize
  let inRange := (pagesIn space arguments).filter fun (page, _) => page < first + pages
  if arguments.discards then
    let kernel := inRange.foldl (fun result (page, mapping) =>
      match mapping.kind, mapping.fileState with
      | .privateAnonymous, _ =>
        let (backing, result) := result.allocateZeroed 1
        result.modifySpace spaceId (·.setPage page { backing := some backing })
      | .privateFile _, .copy => result.modifySpace spaceId (·.setPage page { backing := none })
      | _, _ => result) kernel
    let files := inRange.filterMap fun (_, mapping) =>
      match mapping.kind, mapping.fileState with
      | .privateFile filePage, .copy => some filePage.file
      | _, _ => none
    files.eraseDups.foldl (fun result file => result.syncFile file) kernel
  else if arguments.advice.toNat == MADV_REMOVE then
    inRange.foldl (fun result (_, mapping) =>
      match mapping.kind, mapping.backing with
      | .sharedFile filePage _, _ =>
        match punchContext result filePage with
        | some context => (Files.Fallocate.effect result context .completes).kernel
        | none => result
      | .sharedAnonymous, some backing =>
        { result with backing := result.backing.clearPages backing 1 }
      | _, _ => result) kernel
  else if arguments.advice.toNat == MADV_POPULATE_WRITE then
    inRange.foldl (fun result (page, _) => (result.copyFilePage spaceId page).getD result) kernel
  else if arguments.setsVmaFlags then
    kernel.modifySpace spaceId fun current =>
      let split := current.splitRange first pages
      if arguments.advice.toNat != MADV_WIPEONFORK then split else
        { split with regions := split.regions.map fun page region =>
            if first ≤ page && page < first + pages then { region with wipeOnFork := true }
            else region }
  else kernel

def effect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Arguments)
    (choice : RangeChoice (limit kernel space arguments) Errno.notListedYet) : Effect :=
  if let some error := validate arguments then .returning error.result kernel
  else if arguments.length == 0 then
    let unavailable := match choice with
      | .failed error _ _ => error == Errno.EINVAL &&
          MADV_MERGEABLE ≤ arguments.advice.toNat && arguments.advice.toNat ≤ MADV_NOHUGEPAGE
      | .complete => false
    .returning (if unavailable then Errno.EINVAL.result else 0) kernel
  else match choice with
    | .failed error processed _ =>
      let changed := apply kernel spaceId space arguments processed.val
      let changed := if arguments.setsVmaFlags && error == Errno.EAGAIN then
          changed.modifySpace spaceId (·.splitRange (arguments.address.toNat / BackingStore.pageSize)
            (Range.pageCount arguments.length))
        else changed
      .returning error.result changed
    | .complete =>
      let pages := Range.pageCount arguments.length
      match stop kernel space arguments with
      | some (processed, error) =>
        .returning error.result (apply kernel spaceId space arguments processed)
      | none =>
        .returning (if mappedPrefix space (arguments.address.toNat / BackingStore.pageSize) pages == pages then 0
          else Errno.ENOMEM.result) (apply kernel spaceId space arguments pages)

def Arguments.refusedWhenLocked (arguments : Arguments) : Bool :=
  [MADV_DONTNEED, MADV_FREE, MADV_REMOVE].contains arguments.advice.toNat

def supported (space : AddressSpace) (arguments : Arguments) : Bool :=
  (validate arguments).isSome || (supportedAdvice arguments &&
    (pagesIn space arguments).all (fun (_, mapping) =>
      mapping.kind != .other && mapping.kind != .elfImage) &&
    !(arguments.refusedWhenLocked &&
      space.lockedPagesIn (arguments.address.toNat / BackingStore.pageSize)
        (arguments.address.toNat / BackingStore.pageSize + Range.pageCount arguments.length) != 0) &&
    (arguments.advice.toNat != MADV_FREE ||
      ((pagesIn space arguments).head?.all fun (_, mapping) => mapping.kind != .privateAnonymous)))

def needsUnknownFile (kernel : KernelData) (space : AddressSpace) (arguments : Arguments) : Bool :=
  let known (file : FileId) :=
    (kernel.fileSystem.metadata.get? file).isSome &&
      kernel.fileSystem.contents.get? file matches some (.known ..)
  let reached := match stop kernel space arguments with
    | some (pages, _) => pages + 1
    | none => Range.pageCount arguments.length
  (pagesIn space arguments).any fun (page, mapping) =>
    page < arguments.address.toNat / BackingStore.pageSize + reached &&
    match mapping.kind, mapping.fileState with
    | .privateFile filePage, .copy => arguments.discards && !known filePage.file
    | .privateFile filePage, .file | .sharedFile filePage _, _ =>
      (arguments.populates && !known filePage.file) ||
        (arguments.advice.toNat == MADV_REMOVE &&
          (kernel.fileSystem.metadata.get? filePage.file).isNone)
    | _, _ => false

def choiceRefusal? (kernel : KernelData) (space : AddressSpace) (arguments : Arguments)
    (choice : RangeChoice (limit kernel space arguments) Errno.notListedYet) : Option String :=
  if (validate arguments).isSome || arguments.length == 0 || arguments.advice.toNat != MADV_REMOVE then
    none
  else
    let processed := match choice with
      | .failed _ processed _ => processed.val
      | .complete => limit kernel space arguments
    let first := arguments.address.toNat / BackingStore.pageSize
    let pages := pagesIn space arguments
    if pages.any (fun (page, mapping) => page < first + processed &&
        match mapping.kind with
        | .sharedFile filePage _ =>
          (punchContext kernel filePage).isNone ||
            (kernel.hostFacts.fileIdentitiesMapped.requireHoldsExcept .madviseRemoveIdentities
              matches .error _)
        | _ => false) then
      some MissingFact.madviseRemoveIdentities.reason
    else match choice with
      | .complete => none
      | .failed _ _ _ =>
        if pages.any (fun (page, mapping) => page < first + limit kernel space arguments &&
            match mapping.kind with
            | .sharedFile filePage _ => (punchContext kernel filePage).any fun context =>
                context.fileSystem.journalErrors && context.removesPrivileges
            | _ => false) then
          some "MADV_REMOVE failure may remove file privileges"
        else none

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  if (validate arguments).isNone && arguments.length != 0 &&
      kernel.driverProtects task.space arguments.address.toNat
        (Range.byteLength arguments.length) then
    throw (.gap "madvise of a KVM APIC-access page")
  if !supported space arguments then throw .unsupported
  if (validate arguments).isNone && arguments.length != 0 && needsUnknownFile kernel space arguments then
    throw (.gap "madvise of a file page whose file the state does not know")
  if (validate arguments).isNone && arguments.length != 0 && stopsPastEnd kernel space arguments then
    throw (.gap KernelData.pastEndGapReason)
  let choice ← RangeChoice.read (limit kernel space arguments) Errno.notListedYet
  if let some reason := choiceRefusal? kernel space arguments choice then throw (.gap reason)
  applyEffect (effect kernel task.space space arguments choice)

end LinuxUser.Syscalls.Memory.Madvise
