import LinuxUser.FileSystem.FileMetadata
import LinuxUser.InodeKind
import LinuxUser.Kvm.Object
import LinuxUser.BackingStore
import LinuxUser.TransferSupport

namespace LinuxUser

structure DeviceRange where
  kind : DeviceKind
  major : Nat
  firstMinor : Nat
  count : Nat
  deriving DecidableEq

def DeviceRange.single (kind : DeviceKind) (number : DeviceNumber) : DeviceRange :=
  ⟨kind, number.major, number.minor, 1⟩

def DeviceRange.contains (range : DeviceRange) (kind : DeviceKind) (number : DeviceNumber) :
    Bool :=
  range.kind == kind && range.major == number.major && range.firstMinor ≤ number.minor &&
    number.minor < range.firstMinor + range.count

inductive Driver where
  | null
  | kvm
  | nsm
  deriving DecidableEq, BEq

namespace Driver

def MEM_MAJOR : Nat := 1
def nullMinor : Nat := 3
def MISC_MAJOR : Nat := 10
def KVM_MINOR : Nat := 232

def nullNumber : DeviceNumber := ⟨MEM_MAJOR, nullMinor⟩
def kvmNumber : DeviceNumber := ⟨MISC_MAJOR, KVM_MINOR⟩

def MISC_DYNAMIC_MINOR : Nat := 255

def validDynamicMinor (minor : Nat) : Bool :=
  MISC_DYNAMIC_MINOR < minor && (DeviceNumber.mk MISC_MAJOR minor).valid

def ranges (driver : Driver) (nsmMinor : Option Nat := none) : List DeviceRange :=
  match driver with
  | .null => [.single .character nullNumber]
  | .kvm => [.single .character kvmNumber]
  | .nsm => (nsmMinor.filter validDynamicMinor).toList.map fun minor =>
      .single .character ⟨MISC_MAJOR, minor⟩

def all : List Driver := [.null, .kvm, .nsm]

def registered? (nsmMinor : Option Nat) : SpecialDevice → Option Driver
  | .known kind number => all.find? fun driver => (driver.ranges nsmMinor).any (·.contains kind number)
  | .unknown => none

def keepsState : Driver → Bool
  | .null => false
  | .kvm | .nsm => true

end Driver

namespace Nsm

def requestMax : Nat := 0x1000
def responseMax : Nat := 0x3000

end Nsm

inductive DriverFile where
  | null (node : FileId)
  | nsm (node : FileId)
  | kvm (object : Kvm.Object)
  deriving DecidableEq, BEq

namespace DriverFile

def driver : DriverFile → Driver
  | .null _ => .null
  | .kvm _ => .kvm
  | .nsm _ => .nsm

def node? : DriverFile → Option FileId
  | .null node | .nsm node => some node
  | .kvm (.system node) => some node
  | .kvm (.vm _) | .kvm (.vcpu _) => none

def inodeKind : DriverFile → InodeKind
  | .null _ | .nsm _ | .kvm (.system _) => .characterDevice
  | .kvm (.vm _) | .kvm (.vcpu _) => .anonymous

def canPoll : DriverFile → Bool
  | .null _ | .nsm _ | .kvm _ => false

def kvmObject? : DriverFile → Option Kvm.Object
  | .kvm object => some object
  | .null _ | .nsm _ => none

def readSupport : DriverFile → TransferSupport
  | .null _ => .present
  | .nsm _ | .kvm _ => .absent

def writeSupport : DriverFile → TransferSupport
  | .null _ => .present
  | .nsm _ | .kvm _ => .absent

def preadSupport : DriverFile → TransferSupport
  | .null _ => .present
  | .nsm _ | .kvm _ => .unmodeled

def pwriteSupport : DriverFile → TransferSupport
  | .null _ => .present
  | .nsm _ | .kvm _ => .unmodeled

def unmodeledTransferReason (call : String) : String :=
  s!"{call} of a driver file whose transfer the model does not specify"

end DriverFile

inductive DriverWait where
  | kvmRun (vcpu : KvmVcpuId)
  deriving DecidableEq

namespace DriverWait

def references : DriverWait → List OpenFileId
  | .kvmRun _ => []

def restartBlock (wait : DriverWait) : DriverWait :=
  match wait with
  | .kvmRun _ => wait

end DriverWait

structure TransferRequest where
  position : Nat
  count : Nat
  segments : List (Nat × Nat)

structure MappingRequest where
  offset : Nat
  length : Nat
  sharedOnly : Bool

structure DriverMapping where
  pages : Nat → BackingStore.PageId
  shapeGap? : Option String

end LinuxUser
