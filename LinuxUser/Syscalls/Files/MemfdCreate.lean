import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Transfer

namespace LinuxUser.Syscalls.Files.MemfdCreate

def number : BitVec 64 := 319

def MFD_CLOEXEC : BitVec 32 := 0x1
def MFD_ALLOW_SEALING : BitVec 32 := 0x2
def MFD_HUGETLB : BitVec 32 := 0x4
def MFD_NOEXEC_SEAL : BitVec 32 := 0x8
def MFD_EXEC : BitVec 32 := 0x10

def allFlags : BitVec 32 :=
  MFD_CLOEXEC ||| MFD_ALLOW_SEALING ||| MFD_HUGETLB ||| MFD_NOEXEC_SEAL ||| MFD_EXEC

def hugeSizeBits : BitVec 32 := 0x3f <<< 26

def nameMaxLength : Nat := 249

structure Arguments where
  name : BitVec 64
  flags : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  name := raw.arg1
  flags := raw.arg2.setWidth 32

inductive Flags where
  | valid (flags : BitVec 32)
  | invalid (error : Errno)

def sanitize (setting : Recorded MemfdNoexecScope) (flags : BitVec 32) :
    Except MissingFact Flags := do
  let allowed := if flags &&& MFD_HUGETLB != 0 then allFlags ||| hugeSizeBits else allFlags
  if flags &&& ~~~allowed != 0 then return .invalid Errno.EINVAL
  else if flags &&& MFD_EXEC != 0 && flags &&& MFD_NOEXEC_SEAL != 0 then return .invalid Errno.EINVAL
  else if flags &&& MFD_NOEXEC_SEAL != 0 then return .valid flags
  else
    let setting ← setting.requireExcept .memfdNoexec
    let flags := if flags &&& MFD_EXEC != 0 then flags
      else if setting == .exec then flags ||| MFD_EXEC else flags ||| MFD_NOEXEC_SEAL
    if flags &&& MFD_NOEXEC_SEAL = 0 && setting == .noexecEnforced then return .invalid Errno.EACCES
    else return .valid flags

def initialSeals (flags : BitVec 32) : BitVec 32 :=
  if flags &&& MFD_NOEXEC_SEAL != 0 then FileSeals.F_SEAL_EXEC
  else if flags &&& MFD_ALLOW_SEALING != 0 then 0
  else FileSeals.F_SEAL_SEAL

def initialMode (flags : BitVec 32) : BitVec 32 :=
  if flags &&& MFD_NOEXEC_SEAL != 0 then 0o666 else 0o777

def status : BitVec 32 := 2 ||| OpenFlags.O_LARGEFILE

inductive NameCopy where
  | copied (name : List UInt8)
  | failed (error : Errno)

def copyName (space : AddressSpace) (backing : BackingStore) (address : Nat) : NameCopy :=
  go (nameMaxLength + 1) 0 []
where
  go : Nat → Nat → List UInt8 → NameCopy
    | 0, _, _ => .failed Errno.EINVAL
    | remaining + 1, offset, reversed =>
      let position := address + offset
      if !AddressSpace.isUserAddress position then .failed Errno.EFAULT else
      match space.readByte? backing .read position with
      | none => .failed Errno.EFAULT
      | some 0 => .copied reversed.reverse
      | some byte => go remaining (offset + 1) (byte :: reversed)

inductive NameAllocation where
  | allocated
  | failed
  deriving DecidableEq

namespace NameAllocation

def toAnswers : NameAllocation → List Answer
  | .allocated => []
  | .failed => [.error Errno.ENOMEM]

def read : SysM NameAllocation := do
  match ← peekError? with
  | some error =>
    if error = Errno.ENOMEM then
      let _ ← readAnswer
      return .failed
    else return .allocated
  | _ => return .allocated

end NameAllocation

inductive FileAllocationError where
  | inode
  | outOfMemory
  | systemWideLimit
  deriving DecidableEq

namespace FileAllocationError

def toErrno : FileAllocationError → Errno
  | .inode => .ENOSPC
  | .outOfMemory => .ENOMEM
  | .systemWideLimit => .ENFILE

def ofErrno? (error : Errno) : Option FileAllocationError :=
  if error == Errno.ENOSPC then some .inode
  else if error == Errno.ENOMEM then some .outOfMemory
  else if error == Errno.ENFILE then some .systemWideLimit
  else none

end FileAllocationError

inductive Choice (table : FileTable) (limit : Nat) (descriptorCeiling : Option Nat) where
  | descriptorTableFull
      (full :
        DescriptorReservationFailureAllowed table limit descriptorCeiling 0 .descriptorTableFull)
  | growthRefused
      (refused :
        DescriptorReservationFailureAllowed table limit descriptorCeiling 0 (.growthFailed .refused))
  | fileFailed (reservation : DescriptorReservation table limit 0) (error : FileAllocationError)
  | created (reservation : DescriptorReservation table limit 0)

namespace Choice

def toAnswers {table : FileTable} {limit : Nat} {descriptorCeiling : Option Nat}
    (choice : Choice table limit descriptorCeiling) : List Answer :=
  match choice with
  | .descriptorTableFull _ | .growthRefused _ => [.error Errno.EMFILE]
  | .fileFailed reservation error => [.value reservation.descriptor, .error error.toErrno]
  | .created reservation => [.value reservation.descriptor]

def read (table : FileTable) (limit : Nat) (descriptorCeiling : Option Nat) :
    SysM (Choice table limit descriptorCeiling) := do
  match ← DescriptorReservationChoice.read table limit descriptorCeiling 0 with
  | .failed ⟨.descriptorTableFull, full⟩ => return .descriptorTableFull full
  | .failed ⟨.growthFailed .refused, refused⟩ => return .growthRefused refused
  | .failed ⟨.growthFailed .outOfMemory, _⟩ => throw (.input .invalid)
  | .reserved reservation =>
    match ← peekAnswer? with
    | none => return .created reservation
    | some _ =>
      match ← readAnswer with
      | .error error =>
        let some failure := FileAllocationError.ofErrno? error | throw (.input .invalid)
        return .fileFailed reservation failure
      | _ => throw (.input .invalid)

end Choice

def create (kernel : KernelData) (caller : Task) (flags : BitVec 32)
    (descriptor : DescriptorNumber) : KernelData :=
  let file := kernel.freshFile
  let metadata : FileMetadata := {
    kind := .regular
    fileSystemType := some .tmpfs
    mode := initialMode flags
    owner := caller.credentials.fsuid
    group := caller.credentials.fsgid
    seals := .known (initialSeals flags)
    maxBytes := .known (.exact maxFileOffset)
    deviceInodeKnown := false }
  let fileSystem := { kernel.fileSystem with
    nextFile := file + 1
    metadata := kernel.fileSystem.metadata.insert file metadata
    contents := kernel.fileSystem.contents.insert file (.known 0 {}) }
  { kernel with fileSystem }.installOpenFile caller.fileTable descriptor
    { target := .file file, offset := 0, status } (flags &&& MFD_CLOEXEC != 0)

def effect (kernel : KernelData) (caller : Task) (flags : BitVec 32) {table : FileTable}
    {limit : Nat} {descriptorCeiling : Option Nat} : Choice table limit descriptorCeiling → Effect
  | .descriptorTableFull _ | .growthRefused _ => .returning Errno.EMFILE.result kernel
  | .fileFailed _ error => .returning error.toErrno.result kernel
  | .created reservation =>
    .returning (BitVec.ofNat 64 reservation.descriptor) (create kernel caller flags reservation.descriptor)

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let flags ← match ← liftRequire (sanitize kernel.hostFacts.memfdNoexec arguments.flags) with
    | .invalid error => return error.result
    | .valid flags => pure flags
  if flags &&& MFD_HUGETLB != 0 then throw (.gap "memfd_create with MFD_HUGETLB is outside the model")
  if (← NameAllocation.read) == .failed then return Errno.ENOMEM.result
  checkUserString arguments.name.toNat (nameMaxLength + 1)
  match copyName (← getAddressSpace) kernel.backing arguments.name.toNat with
  | .failed error => return error.result
  | .copied _ =>
    let table ← getFileTable
    let limit ← resourceLimit RLIMIT_NOFILE
    let choice ← Choice.read table limit.soft.toNat kernel.descriptorCeilingNat
    applyEffect (effect kernel (← getCurrentTask) flags choice)

end LinuxUser.Syscalls.Files.MemfdCreate
