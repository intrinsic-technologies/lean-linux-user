import LinuxUser.FileSystem.Operations
import LinuxUser.FileSystem.Permission
import LinuxUser.FileMode
import LinuxUser.Memory.FileMapping

namespace LinuxUser

def FileMetadata.removePrivileges (metadata : FileMetadata)
    (credentials : Credentials) : FileMetadata :=
  if credentials.capabilities.fsetid then metadata else
  let removed := FileMode.S_ISUID |||
    (if metadata.mode &&& FileMode.S_IXGRP != 0 || !credentials.inGroup metadata.group then
      FileMode.S_ISGID else 0)
  { metadata with mode := metadata.mode &&& ~~~removed }

def FileMetadata.removesPrivileges (metadata : FileMetadata) (credentials : Credentials) : Bool :=
  metadata.removePrivileges credentials != metadata

def KernelData.truncateFileContents (kernel : KernelData) (file : FileId) (size : Nat) : KernelData :=
  match kernel.fileSystem.contents.get? file with
  | none => kernel
  | some contents =>
    let (backing, contents) := contents.truncate kernel.backing size
    ({ kernel with backing, fileSystem := kernel.fileSystem.setContents file contents } :
      KernelData).syncFile file

def KernelData.truncateFile (kernel : KernelData) (file : FileId) (size : Nat)
    (credentials : Credentials) : KernelData :=
  match kernel.fileSystem.contents.get? file with
  | none => kernel
  | some _ =>
    let kernel := kernel.truncateFileContents file size
    { kernel with fileSystem := { kernel.fileSystem with
        metadata := kernel.fileSystem.metadata.modify file
          (·.removePrivileges credentials) } }

def KernelData.writeFile (kernel : KernelData) (file : FileId) (position : Nat)
    (bytes : List UInt8) : KernelData :=
  if bytes.isEmpty then kernel else match kernel.fileSystem.contents.get? file with
  | some (.known size pages) =>
    let (backing, pages) := bytes.zipIdx.foldl (init := (kernel.backing, pages))
      fun (backing, pages) (byte, offset) =>
        let location := position + offset
        let index := location / BackingStore.pageSize
        let pageOffset := location % BackingStore.pageSize
        match pages.get? index with
        | some page => (backing.write page pageOffset byte, pages)
        | none =>
          let (page, backing) := backing.allocate 1
          let backing := (backing.clearPages page 1).write page pageOffset byte
          (backing, pages.insert index page)
    let contents := FileContents.known (max size (position + bytes.length)) pages
    ({ kernel with backing, fileSystem := kernel.fileSystem.setContents file contents } :
      KernelData).syncFile file
  | some (.unknown size) =>
    let contents := FileContents.unknown (size.map (max · (position + bytes.length)))
    { kernel with fileSystem := kernel.fileSystem.setContents file contents }
  | none => kernel

def KernelData.zeroFileRange (kernel : KernelData) (file : FileId) (offset length : Nat) :
    KernelData :=
  match kernel.fileSystem.contents.get? file with
  | some (.known _ pages) =>
    let stop := offset + length
    let backing := pages.foldl (init := kernel.backing) fun backing index page =>
      let first := max offset (index * BackingStore.pageSize)
      let last := min stop ((index + 1) * BackingStore.pageSize)
      (List.range (last - first)).foldl (init := backing) fun backing byte =>
        backing.write page ((first + byte) % BackingStore.pageSize) 0
    { kernel with backing }
  | some (.unknown _) | none => kernel

def KernelData.removeFilePrivileges (kernel : KernelData) (file : FileId)
    (credentials : Credentials) : KernelData :=
  { kernel with fileSystem := { kernel.fileSystem with
      metadata := kernel.fileSystem.metadata.modify file
        (·.removePrivileges credentials) } }

def KernelData.setOpenFileOffset (kernel : KernelData) (id : OpenFileId)
    (openFile : OpenFile) (offset : Nat) : KernelData :=
  { kernel with openFiles := kernel.openFiles.insert id { openFile with offset } }

end LinuxUser
