import LinuxUser.Syscalls.Memory.Operations
import LinuxUser.Syscalls.UserMemory
import LinuxUser.FileSystem.Permission

namespace LinuxUser.Syscalls.Memory.Mincore

def number : BitVec 64 := 27

structure Arguments where
  address : BitVec 64
  length : BitVec 64
  vector : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1, raw.arg2, raw.arg3⟩

def Arguments.pages (arguments : Arguments) : Nat := Range.pageCount arguments.length

def validate (arguments : Arguments) : Option Errno :=
  if arguments.address.toNat % 4096 != 0 then some Errno.EINVAL
  else if !AddressSpace.isUserRange arguments.address.toNat arguments.length.toNat then some Errno.ENOMEM
  else if !AddressSpace.isUserRange arguments.vector.toNat arguments.pages then some Errno.EFAULT
  else none

def forcedResident (kernel : KernelData) (credentials : Credentials) (file : FileId) : Bool :=
  match kernel.fileSystem.metadata.get? file with
  | none => false
  | some metadata =>
    !credentials.ownerOrCapable metadata &&
      (metadata.immutable ||
        checkPermission metadata credentials { write := true } matches .denied)

def forced (kernel : KernelData) (space : AddressSpace) (credentials : Credentials)
    (address : Nat) : Bool :=
  match (space.mappingAt? address).bind (·.kind.filePage?) with
  | some page => forcedResident kernel credentials page.file
  | none => false

def reported (space : AddressSpace) (arguments : Arguments) : Nat :=
  mappedPrefix space (arguments.address.toNat / 4096) arguments.pages

def admitted (kernel : KernelData) (space : AddressSpace) (credentials : Credentials)
    (arguments : Arguments) (bytes : List Nat) : Bool :=
  bytes.length ≤ reported space arguments &&
    bytes.length ≤ space.accessiblePrefix kernel.backing .write arguments.vector.toNat bytes.length &&
    bytes.zipIdx.all fun (byte, index) =>
      byte ≤ 1 && (!forced kernel space credentials (arguments.address.toNat + index * 4096) || byte == 1)

inductive Choice where
  | stored (bytes : List Nat)
  | unavailable

def Choice.toAnswers : Choice → List Answer
  | .stored bytes => .value bytes.length :: bytes.map .value
  | .unavailable => [.error Errno.EAGAIN]

def Choice.read : SysM Choice := do
  match ← readAnswer with
  | .error error => if error == Errno.EAGAIN then return .unavailable else throw (.input .invalid)
  | .value count =>
    let items ← readAnswers count
    let bytes ← items.mapM fun answer => do
      let .value byte := answer | throw (.input .invalid)
      pure byte
    return .stored bytes
  | _ => throw (.input .invalid)

def effect (kernel : KernelData) (space : AddressSpace) (credentials : Credentials)
    (arguments : Arguments) (choice : Choice) : Option Effect :=
  if let some error := validate arguments then some (.returning error.result kernel) else
  match choice with
  | .unavailable => some (.returning Errno.EAGAIN.result kernel)
  | .stored bytes => do
    guard (admitted kernel space credentials arguments bytes)
    let kernel ← kernel.copyToUser arguments.vector.toNat (bytes.map UInt8.ofNat)
    let reported := reported space arguments
    return .returning (if bytes.length < reported then Errno.EFAULT.result
      else if reported < arguments.pages then Errno.ENOMEM.result else 0) kernel

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let space ← getAddressSpace
  let kernel := (← get).kernel
  if let some error := validate arguments then return error.result
  checkUserAccess .write arguments.vector.toNat (reported space arguments)
  let credentials := (← getCurrentTask).credentials
  let choice ← Choice.read
  if let .stored bytes := choice then
    let reported := reported space arguments
    checkShortCopyFault bytes.length
      (min reported (space.accessiblePrefix kernel.backing .write arguments.vector.toNat reported))
  let some result := effect kernel space credentials arguments choice
    | throw (.input .invalid)
  applyEffect result

end LinuxUser.Syscalls.Memory.Mincore
