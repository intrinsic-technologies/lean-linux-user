import Std
import LinuxUser.Recorded
import LinuxUser.FileSystem.Device
import LinuxUser.FileSystem.Type

namespace LinuxUser

abbrev FileId := Nat

abbrev UserId := UInt32

abbrev GroupId := UInt32

inductive FileKind where
  | regular
  | directory
  | symbolicLink (target : List UInt8)
  | device (device : SpecialDevice)
  deriving DecidableEq, BEq

structure FileSeals where
  recorded : Recorded (BitVec 32)
  deriving DecidableEq, BEq

namespace FileSeals

def unknown : FileSeals := ⟨.unknown⟩

def known (seals : BitVec 32) : FileSeals := ⟨.known seals⟩

def F_SEAL_SEAL : BitVec 32 := 0x1
def F_SEAL_SHRINK : BitVec 32 := 0x2
def F_SEAL_GROW : BitVec 32 := 0x4
def F_SEAL_WRITE : BitVec 32 := 0x8
def F_SEAL_FUTURE_WRITE : BitVec 32 := 0x10
def F_SEAL_EXEC : BitVec 32 := 0x20

def holdsAny (seals : FileSeals) (bits : BitVec 32) : Bool :=
  seals.recorded.assume .unrecordedSeals 0 &&& bits != 0

def writeSealed (seals : FileSeals) : Bool :=
  seals.holdsAny (F_SEAL_WRITE ||| F_SEAL_FUTURE_WRITE)

end FileSeals
structure MaxBytesBounds where
  low : Nat
  high : Nat
  deriving DecidableEq, BEq

def MaxBytesBounds.exact (maximum : Nat) : MaxBytesBounds := ⟨maximum, maximum⟩

def FileKind.specialDevice? : FileKind → Option SpecialDevice
  | .device specialDevice => some specialDevice
  | .regular | .directory | .symbolicLink _ => none

structure FileMetadata where
  kind : FileKind
  fileSystemType : Option FileSystemType := none
  mode : BitVec 32
  owner : UserId
  group : GroupId
  device : Nat := 0
  inode : Nat := 0
  deviceInodeKnown : Bool := true
  linkCount : Nat := 1
  maxBytes : Recorded MaxBytesBounds := .unknown
  appendOnly : Bool := false
  immutable : Bool := false
  encrypted : Option Bool := some false
  verity : Option Bool := some false
  dax : Option Bool := some false
  fileCapabilities : Recorded Bool := .unknown
  hasAcl : Bool := false
  mountPoint : Bool := false
  readOnlyMount : Bool := false
  noDeviceMount : Bool := false
  noExecMount : Bool := false
  mountFlagsKnown : Bool := false
  seals : FileSeals := .unknown
  deriving DecidableEq

namespace Statfs

def ST_RDONLY : Nat := 0x0001
def ST_NOSUID : Nat := 0x0002
def ST_NODEV : Nat := 0x0004
def ST_NOEXEC : Nat := 0x0008
def ST_VALID : Nat := 0x0020
def ST_NOATIME : Nat := 0x0400
def ST_NODIRATIME : Nat := 0x0800
def ST_RELATIME : Nat := 0x1000

def TMPFS_MAGIC : Nat := 0x01021994

end Statfs

def FileMetadata.entersMount (metadata : FileMetadata) : Bool :=
  metadata.kind == .directory && metadata.fileSystemType.any (·.properties.entersMount) &&
    metadata.mountFlagsKnown

end LinuxUser
