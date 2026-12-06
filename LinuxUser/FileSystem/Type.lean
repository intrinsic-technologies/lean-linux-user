import LinuxUser.FileSystem.Ext4
import LinuxUser.FileSystem.Shmem

namespace LinuxUser

inductive FileSystemType where
  | ext4
  | tmpfs
  | devtmpfs
  | hugetlbfs
  | other
  deriving DecidableEq, BEq

def FileSystemType.name : FileSystemType → String
  | .ext4 => "ext4"
  | .tmpfs => "tmpfs"
  | .devtmpfs => "devtmpfs"
  | .hugetlbfs => "hugetlbfs"
  | .other => "other"

structure FileSystemType.Properties where
  implementation : Option FileSystemImplementation
  resolvesNames : Bool
  modelsGetattr : Bool
  entersMount : Bool
  createsFiles : Bool
  modelsFileCalls : Bool
  modelsOnlyDeviceNodes : Bool
  deviceNodeSize : Option Nat
  refusesTerminalIoctls : Bool
  chargesPagesOnFault : Bool
  mapsPastEndHugePage : Bool
  writesBackOnSync : Bool
  keepsFixedAddress : Bool

def FileSystemType.properties : FileSystemType → FileSystemType.Properties
  | .ext4 => {
      implementation := some .ext4, resolvesNames := true, modelsGetattr := true
      entersMount := false, createsFiles := true, modelsFileCalls := true
      modelsOnlyDeviceNodes := false, deviceNodeSize := none, refusesTerminalIoctls := true
      chargesPagesOnFault := false, mapsPastEndHugePage := false, writesBackOnSync := true
      keepsFixedAddress := true }
  | .tmpfs => {
      implementation := some .shmem, resolvesNames := true, modelsGetattr := true
      entersMount := false, createsFiles := true, modelsFileCalls := true
      modelsOnlyDeviceNodes := false, deviceNodeSize := some 0, refusesTerminalIoctls := true
      chargesPagesOnFault := true, mapsPastEndHugePage := true, writesBackOnSync := false
      keepsFixedAddress := true }
  | .devtmpfs => {
      implementation := some .shmem, resolvesNames := true, modelsGetattr := true
      entersMount := true, createsFiles := false
      modelsFileCalls := false, modelsOnlyDeviceNodes := true, deviceNodeSize := some 0
      refusesTerminalIoctls := false, chargesPagesOnFault := true, mapsPastEndHugePage := true
      writesBackOnSync := false, keepsFixedAddress := true }
  | .hugetlbfs => {
      implementation := none, resolvesNames := false, modelsGetattr := false
      entersMount := false, createsFiles := false
      modelsFileCalls := false, modelsOnlyDeviceNodes := false, deviceNodeSize := none
      refusesTerminalIoctls := false, chargesPagesOnFault := true, mapsPastEndHugePage := true
      writesBackOnSync := false, keepsFixedAddress := false }
  | .other => {
      implementation := none, resolvesNames := false, modelsGetattr := false
      entersMount := false, createsFiles := false
      modelsFileCalls := false, modelsOnlyDeviceNodes := false, deviceNodeSize := none
      refusesTerminalIoctls := false, chargesPagesOnFault := true, mapsPastEndHugePage := true
      writesBackOnSync := true, keepsFixedAddress := false }

end LinuxUser
