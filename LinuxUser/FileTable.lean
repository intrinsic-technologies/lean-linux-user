import LinuxUser.FileSystem.State
import LinuxUser.Eventfd
import LinuxUser.Timerfd
import LinuxUser.Pipe
import LinuxUser.Epoll
import LinuxUser.Syscalls.Errno
import LinuxUser.Ids
import LinuxUser.Driver
import LinuxUser.Syscalls.Files.OpenFlags
import LinuxUser.Tty
import LinuxUser.Socket
import Std.Data.TreeMap

namespace LinuxUser

abbrev DescriptorNumber := Nat

inductive OpenTarget where
  | file (id : FileId)
  | tty (id : TtyId)
  | eventfd (state : Eventfd.State)
  | timerfd (state : Timerfd.State)
  | pipe (id : PipeId)
  | epoll (state : Epoll.State)
  | socket (id : SocketId)
  | driver (file : DriverFile)
  | external
  deriving DecidableEq, BEq

inductive KindTest (α : Type) where
  | is (value : α)
  | isNot
  | unknown

def OpenTarget.testFile : OpenTarget → KindTest FileId
  | .file id => .is id
  | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .driver _ => .isNot
  | .external => .unknown

def OpenTarget.testTty : OpenTarget → KindTest TtyId
  | .tty id => .is id
  | .file _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .driver _ => .isNot
  | .external => .unknown

def OpenTarget.testEventfd : OpenTarget → KindTest Eventfd.State
  | .eventfd state => .is state
  | .file _ | .tty _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .driver _ => .isNot
  | .external => .unknown

def OpenTarget.testTimerfd : OpenTarget → KindTest Timerfd.State
  | .timerfd state => .is state
  | .file _ | .tty _ | .eventfd _ | .pipe _ | .epoll _ | .socket _ | .driver _ => .isNot
  | .external => .unknown

def OpenTarget.testPipe : OpenTarget → KindTest PipeId
  | .pipe id => .is id
  | .file _ | .tty _ | .eventfd _ | .timerfd _ | .epoll _ | .socket _ | .driver _ => .isNot
  | .external => .unknown

def OpenTarget.testEpoll : OpenTarget → KindTest Epoll.State
  | .epoll state => .is state
  | .file _ | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .socket _ | .driver _ => .isNot
  | .external => .unknown

def OpenTarget.testSocket : OpenTarget → KindTest SocketId
  | .socket id => .is id
  | .file _ | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .driver _ => .isNot
  | .external => .unknown

def OpenTarget.testDriverFile : OpenTarget → KindTest DriverFile
  | .driver driverFile => .is driverFile
  | .file _ | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ => .isNot
  | .external => .unknown

def OpenTarget.testKvmObject : OpenTarget → KindTest Kvm.Object
  | .driver (.kvm object) => .is object
  | .driver (.null _) | .driver (.nsm _) | .file _ | .tty _ | .eventfd _ | .timerfd _ | .pipe _
  | .epoll _ | .socket _ => .isNot
  | .external => .unknown

structure OpenTarget.Properties where
  inodeKind : InodeKind
  canPoll : Bool
  readSupport : TransferSupport
  readvSupport : TransferSupport
  writeSupport : TransferSupport
  writevSupport : TransferSupport
  preadSupport : TransferSupport
  pwriteSupport : TransferSupport

def OpenTarget.properties : OpenTarget → Option OpenTarget.Properties
  | .file _ =>
    some { inodeKind := .file, canPoll := false
           readSupport := .present, readvSupport := .present
           writeSupport := .present, writevSupport := .present
           preadSupport := .present, pwriteSupport := .present }
  | .tty _ =>
    some { inodeKind := .characterDevice, canPoll := true
           readSupport := .present, readvSupport := .unmodeled
           writeSupport := .present, writevSupport := .present
           preadSupport := .absent, pwriteSupport := .absent }
  | .eventfd _ =>
    some { inodeKind := .anonymous, canPoll := true
           readSupport := .present, readvSupport := .unmodeled
           writeSupport := .present, writevSupport := .unmodeled
           preadSupport := .unmodeled, pwriteSupport := .unmodeled }
  | .timerfd _ =>
    some { inodeKind := .anonymous, canPoll := true
           readSupport := .present, readvSupport := .unmodeled
           writeSupport := .absent, writevSupport := .unmodeled
           preadSupport := .absent, pwriteSupport := .unmodeled }
  | .pipe _ =>
    some { inodeKind := .fifo, canPoll := true
           readSupport := .present, readvSupport := .present
           writeSupport := .present, writevSupport := .present
           preadSupport := .absent, pwriteSupport := .absent }
  | .epoll _ =>
    some { inodeKind := .anonymous, canPoll := true
           readSupport := .absent, readvSupport := .unmodeled
           writeSupport := .absent, writevSupport := .unmodeled
           preadSupport := .unmodeled, pwriteSupport := .unmodeled }
  | .socket _ =>
    some { inodeKind := .socket, canPoll := true
           readSupport := .present, readvSupport := .present
           writeSupport := .present, writevSupport := .present
           preadSupport := .absent, pwriteSupport := .absent }
  | .driver driverFile =>
    some { inodeKind := driverFile.inodeKind, canPoll := driverFile.canPoll
           readSupport := driverFile.readSupport, readvSupport := driverFile.readSupport
           writeSupport := driverFile.writeSupport, writevSupport := driverFile.writeSupport
           preadSupport := driverFile.preadSupport, pwriteSupport := driverFile.pwriteSupport }
  | .external => none

def OpenTarget.canPoll (target : OpenTarget) : Option Bool := target.properties.map (·.canPoll)

def OpenTarget.inodeKind (target : OpenTarget) : Option InodeKind :=
  target.properties.map (·.inodeKind)

def OpenTarget.unmodeledTransferReason (call : String) : OpenTarget → String
  | .driver _ => DriverFile.unmodeledTransferReason call
  | .file _ | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .external =>
    s!"unsupported {call} target"

structure OpenFile where
  target : OpenTarget
  offset : Nat
  status : BitVec 32
  deriving DecidableEq, BEq

structure DescriptorEntry where
  openFileId : OpenFileId
  closeOnExec : Bool
  deriving DecidableEq, BEq

structure FileTable where
  descriptors : Std.TreeMap DescriptorNumber DescriptorEntry compare
  highWaterMark : Nat := 0

structure OpenFileTable where
  openFiles : Std.TreeMap OpenFileId OpenFile compare
  nextOpenFile : OpenFileId

namespace FileTable

def empty : FileTable where
  descriptors := {}

instance : Inhabited FileTable := ⟨empty⟩

def lowestFree (table : FileTable) (limit : Nat)
    (minimum descriptor : DescriptorNumber) : Bool :=
  minimum ≤ descriptor && descriptor < limit && (table.descriptors.get? descriptor).isNone &&
    (List.range descriptor).all fun candidate =>
      candidate < minimum || (table.descriptors.get? candidate).isSome

abbrev LowestFree (table : FileTable) (limit : Nat)
    (minimum descriptor : DescriptorNumber) : Prop :=
  table.lowestFree limit minimum descriptor = true

abbrev NoFree (table : FileTable) (limit : Nat) (minimum : DescriptorNumber) : Prop :=
  (List.range limit).all (fun descriptor =>
    descriptor < minimum || (table.descriptors.get? descriptor).isSome) = true

def hasFree (table : FileTable) (limit : Nat) (minimum : DescriptorNumber) : Bool :=
  (List.range limit).any fun descriptor =>
    minimum ≤ descriptor && (table.descriptors.get? descriptor).isNone

abbrev HasFree (table : FileTable) (limit : Nat) (minimum : DescriptorNumber) : Prop :=
  table.hasFree limit minimum = true

def erase (table : FileTable) (descriptor : DescriptorNumber) : FileTable :=
  { table with descriptors := table.descriptors.erase descriptor }

def copy (table : FileTable) : FileTable :=
  { table with highWaterMark := 0 }

def closeOnExec (table : FileTable) : FileTable :=
  { table with descriptors := table.descriptors.filter fun _ entry => !entry.closeOnExec }

def insert (table : FileTable) (descriptor : DescriptorNumber)
    (entry : DescriptorEntry) : FileTable :=
  { descriptors := table.descriptors.insert descriptor entry
    highWaterMark := max table.highWaterMark (descriptor + 1) }

def slotsPerWord : Nat := 64

def initialCapacity : Nat := slotsPerWord

def minCapacity (table : FileTable) : Nat :=
  let installed := max initialCapacity table.highWaterMark
  match table.descriptors.maxKey? with
  | some highest => max installed (highest + 1)
  | none => installed

def lowestFreeFrom (table : FileTable) (minimum : DescriptorNumber) : DescriptorNumber :=
  go table.descriptors.size minimum
where
  go : Nat → DescriptorNumber → DescriptorNumber
    | 0, descriptor => descriptor
    | fuel + 1, descriptor =>
      if table.descriptors.contains descriptor then go fuel (descriptor + 1) else descriptor

def mayNeedGrowthAt (table : FileTable) (descriptor : DescriptorNumber) : Bool :=
  table.minCapacity ≤ descriptor

abbrev MayNeedGrowthAt (table : FileTable) (descriptor : DescriptorNumber) : Prop :=
  table.mayNeedGrowthAt descriptor = true

def firstSizeCappedDescriptor : Nat := 2 ^ 27

def growthMayBeRefused (table : FileTable) (descriptorCeiling : Option Nat)
    (descriptor : DescriptorNumber) : Bool :=
  table.mayNeedGrowthAt descriptor &&
    (firstSizeCappedDescriptor ≤ descriptor || match descriptorCeiling with
      | none => true
      | some ceiling => ceiling / slotsPerWord * slotsPerWord ≤ descriptor)

def slotBytes : Nat := 8

def copyRefused (table : FileTable) (ceiling : Nat) : Bool :=
  let wanted := match table.descriptors.maxKey? with
    | some highest => (highest + slotsPerWord) / slotsPerWord * slotsPerWord
    | none => initialCapacity
  let rounded := wanted.nextPowerOfTwo
  let size := if ceiling < rounded then ceiling / slotsPerWord * slotsPerWord else rounded
  initialCapacity < wanted && (size < wanted || (BitVec.intMax 32).toNat / slotBytes < size)

abbrev GrowthMayBeRefused (table : FileTable) (descriptorCeiling : Option Nat)
    (descriptor : DescriptorNumber) : Prop :=
  table.growthMayBeRefused descriptorCeiling descriptor = true

inductive GrowthError where
  | outOfMemory
  | refused
  deriving DecidableEq

def GrowthError.toErrno : GrowthError → Syscalls.Errno
  | .outOfMemory => Syscalls.Errno.ENOMEM
  | .refused => Syscalls.Errno.EMFILE

abbrev GrowthError.Allowed (table : FileTable) (descriptorCeiling : Option Nat)
    (descriptor : DescriptorNumber) : GrowthError → Prop
  | .outOfMemory => table.MayNeedGrowthAt descriptor
  | .refused => table.GrowthMayBeRefused descriptorCeiling descriptor

end FileTable

namespace OpenFile

def hasFlag (openFile : OpenFile) (flag : BitVec 32) : Bool :=
  openFile.status &&& flag != 0

def Readable (openFile : OpenFile) : Prop :=
  openFile.hasFlag Syscalls.Files.OpenFlags.O_PATH = false ∧
    (openFile.status.toNat % 4 = 0 ∨ openFile.status.toNat % 4 = 2)

instance (openFile : OpenFile) : Decidable (Readable openFile) := by
  unfold Readable
  infer_instance

def readable? (openFile : OpenFile) : Option (PLift (Readable openFile)) :=
  if readable : Readable openFile then some ⟨readable⟩ else none

def Writable (openFile : OpenFile) : Prop :=
  openFile.hasFlag Syscalls.Files.OpenFlags.O_PATH = false ∧
    (openFile.status.toNat % 4 = 1 ∨ openFile.status.toNat % 4 = 2)

instance (openFile : OpenFile) : Decidable (Writable openFile) := by
  unfold Writable
  infer_instance

def writable? (openFile : OpenFile) : Option (PLift (Writable openFile)) :=
  if writable : Writable openFile then some ⟨writable⟩ else none

end OpenFile

namespace OpenFileTable

def empty : OpenFileTable where
  openFiles := {}
  nextOpenFile := 0

instance : Inhabited OpenFileTable := ⟨empty⟩

def mapEpolls (openFiles : OpenFileTable) (f : Epoll.State → Epoll.State) : OpenFileTable :=
  { openFiles with openFiles := openFiles.openFiles.map fun _ opened =>
      match opened.target.testEpoll with
      | .is state => { opened with target := .epoll (f state) }
      | .isNot | .unknown => opened }

def insert (openFiles : OpenFileTable) (id : OpenFileId)
    (openFile : OpenFile) : OpenFileTable :=
  { openFiles with openFiles := openFiles.openFiles.insert id openFile }

def erase (openFiles : OpenFileTable) (id : OpenFileId) : OpenFileTable :=
  { openFiles with openFiles := openFiles.openFiles.erase id }.mapEpolls
    (·.remove (·.file == id))

def pipeDescriptionCounts (table : OpenFileTable) : Std.TreeMap PipeId Nat compare :=
  table.openFiles.foldl (fun counts _ opened =>
    if opened.hasFlag Syscalls.Files.OpenFlags.O_PATH then counts
    else match opened.target.testPipe with
      | .is id => counts.insert id (counts.getD id 0 + 1)
      | .isNot | .unknown => counts) {}

end OpenFileTable

end LinuxUser
