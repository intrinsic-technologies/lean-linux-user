import LinuxUser.KernelState

namespace LinuxUserPrelude

open LinuxUser

def fileBytes? (state : KernelState) (id : FileId) : Option (Option (List UInt8)) :=
  (state.external.fileSystem.contents.get? id).map fun contents =>
    contents.size?.bind fun size => contents.read state.external.backing 0 size

structure ObservableView where
  ttys : TtyId → Option Tty
  sizes : FileId → Option (Option Nat)
  files : FileId → Option (Option (List UInt8))
  metadata : FileId → Option FileMetadata
  descriptors : DescriptorNumber → Option DescriptorEntry
  openFiles : OpenFileId → Option OpenFile

def view (table : FileTableId) (state : KernelState) : ObservableView where
  ttys := state.external.tty?
  sizes id := (state.external.fileSystem.contents.get? id).map FileContents.size?
  files := fileBytes? state
  metadata := state.external.fileSystem.metadata.get?
  descriptors := fun descriptor =>
    (state.external.fileTable? table).bind fun fileTable => fileTable.descriptors.get? descriptor
  openFiles := state.external.openFiles.openFiles.get?

end LinuxUserPrelude
