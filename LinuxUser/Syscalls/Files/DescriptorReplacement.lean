import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.OpenFileRelease

namespace LinuxUser.Syscalls.Files.DescriptorReplacement

def ksysDup3Errno (error : FileTable.GrowthError) : Errno :=
  if error = .refused then Errno.EBADF else error.toErrno

def mayBeReserved (table : FileTable) (newDescriptor : DescriptorNumber) (shared : Bool) : Bool :=
  (table.descriptors.get? newDescriptor).isNone && shared

abbrev MayBeReserved (table : FileTable) (newDescriptor : DescriptorNumber) (shared : Bool) :
    Prop :=
  mayBeReserved table newDescriptor shared = true

def readsAnswer (table : FileTable) (newDescriptor : DescriptorNumber) (shared : Bool) : Bool :=
  table.mayNeedGrowthAt newDescriptor || mayBeReserved table newDescriptor shared

abbrev ReadsAnswer (table : FileTable) (newDescriptor : DescriptorNumber) (shared : Bool) : Prop :=
  readsAnswer table newDescriptor shared = true

inductive Choice (table : FileTable) (descriptorCeiling : Option Nat)
    (newDescriptor : DescriptorNumber) (shared : Bool) where
  | installed (unread : ¬ReadsAnswer table newDescriptor shared)
  | installedAfterAnswer (reads : ReadsAnswer table newDescriptor shared)
  | growthFailed (error : FileTable.GrowthError)
      (allowed : FileTable.GrowthError.Allowed table descriptorCeiling newDescriptor error)
  | busy (reserved : MayBeReserved table newDescriptor shared)

namespace Choice

def toAnswers {table : FileTable} {descriptorCeiling : Option Nat}
    {newDescriptor : DescriptorNumber} {shared : Bool} :
    Choice table descriptorCeiling newDescriptor shared → List Answer
  | .installed _ => []
  | .installedAfterAnswer _ => [.value 0]
  | .growthFailed error _ => [.error (ksysDup3Errno error)]
  | .busy _ => [.error Errno.EBUSY]

def read (table : FileTable) (descriptorCeiling : Option Nat) (newDescriptor : DescriptorNumber)
    (shared : Bool) : SysM (Choice table descriptorCeiling newDescriptor shared) := do
  if reads : ReadsAnswer table newDescriptor shared then
    match ← readAnswer with
    | .value 0 => return .installedAfterAnswer reads
    | .error error =>
      if error = Errno.EBUSY then
        if reserved : MayBeReserved table newDescriptor shared then
          return .busy reserved
        else throw (.input .invalid)
      else if error = Errno.ENOMEM then
        if allowed : table.MayNeedGrowthAt newDescriptor then
          return .growthFailed .outOfMemory allowed
        else throw (.input .invalid)
      else if error = Errno.EBADF then
        if allowed : table.GrowthMayBeRefused descriptorCeiling newDescriptor then
          return .growthFailed .refused allowed
        else throw (.input .invalid)
      else throw (.input .invalid)
    | _ => throw (.input .invalid)
  else return .installed reads

end Choice

def install (kernel : KernelData) (caller : Task) {table : FileTable}
    (old : DescriptorContext kernel table) (replaced : Option (DescriptorContext kernel table))
    (newDescriptor : DescriptorNumber) (closeOnExec : Bool) : KernelData :=
  let entry : DescriptorEntry := { openFileId := old.entry.openFileId, closeOnExec }
  let kernel := kernel.modifyFileTable caller.fileTable (·.insert newDescriptor entry)
  match replaced with
  | some replaced => kernel.releaseOpenFile replaced.entry.openFileId
  | none => kernel

def effect (kernel : KernelData) (caller : Task) {table : FileTable}
    {descriptorCeiling : Option Nat} {shared : Bool} (old : DescriptorContext kernel table)
    (replaced : Option (DescriptorContext kernel table)) (newDescriptor : DescriptorNumber)
    (closeOnExec : Bool) : Choice table descriptorCeiling newDescriptor shared → Effect
  | .installed _ | .installedAfterAnswer _ =>
    .returning ((BitVec.ofNat 32 newDescriptor).signExtend 64)
      (install kernel caller old replaced newDescriptor closeOnExec)
  | .growthFailed error _ => .returning (ksysDup3Errno error).result kernel
  | .busy _ => .returning Errno.EBUSY.result kernel

def execute (oldDescriptor newDescriptor : DescriptorNumber) (closeOnExec : Bool) :
    SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let limit ← resourceLimit RLIMIT_NOFILE
  if limit.soft.toNat ≤ newDescriptor then return Errno.EBADF.result
  let some old ← descriptorContext? kernel table oldDescriptor
    | return Errno.EBADF.result
  let replaced ← descriptorContext? kernel table newDescriptor
  if isDangling kernel table newDescriptor then
    return Errno.EBUSY.result
  let callerTid ← getCurrent
  let caller ← getCurrentTask
  let choice ← Choice.read table kernel.descriptorCeilingNat newDescriptor
    (kernel.fileTableShared callerTid caller.fileTable)
  if choice matches .installed _ | .installedAfterAnswer _ then
    if let some replaced := replaced then
      let entry : DescriptorEntry := { openFileId := old.entry.openFileId, closeOnExec }
      let installed := kernel.modifyFileTable caller.fileTable (·.insert newDescriptor entry)
      if let some reason := installed.pipeReleaseGap? replaced.entry.openFileId then
        throw (.gap reason)
  applyRelease (effect kernel caller old replaced newDescriptor closeOnExec choice)

end LinuxUser.Syscalls.Files.DescriptorReplacement
