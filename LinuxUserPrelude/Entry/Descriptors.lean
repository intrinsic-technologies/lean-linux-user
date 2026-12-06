import LinuxUserPrelude.Entry.Valid
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.OpenFlags
import LinuxUser.Syscalls.Files.Transfer

namespace LinuxUserPrelude

open LinuxUser

def STDIN_FILENO : DescriptorNumber := 0

def STDOUT_FILENO : DescriptorNumber := 1

def STDERR_FILENO : DescriptorNumber := 2

def standardDescriptors : List DescriptorNumber := [STDIN_FILENO, STDOUT_FILENO, STDERR_FILENO]

def keptFile? (launch : Loader.Launch) (descriptor : DescriptorNumber) : Option OpenFile := do
  let (descriptors, openFiles) := Loader.closeOnExec launch.inherited
  let entry ← descriptors.descriptors.get? descriptor
  openFiles.openFiles.get? entry.openFileId

def KeptOn (launch : Loader.Launch) (descriptor : DescriptorNumber) (target : OpenTarget) : Prop :=
  (keptFile? launch descriptor).map (·.target) = some target

def keptTty? (launch : Loader.Launch) (descriptor : DescriptorNumber) : Option TtyId := do
  let file ← keptFile? launch descriptor
  let .tty id := file.target | none
  if launch.inherited.ttys.contains id then some id else none

def keptOnPtyMaster (launch : Loader.Launch) (descriptor : DescriptorNumber) : Bool :=
  (do
    let id ← keptTty? launch descriptor
    let tty ← launch.inherited.ttys.get? id
    if tty.isPtyMaster then some () else none).isSome

def keptOutputTty? (launch : Loader.Launch) (descriptor : DescriptorNumber) : Option TtyId := do
  let file ← keptFile? launch descriptor
  if !decide (OpenFile.Writable file) then none
  if file.status &&& Syscalls.Files.OpenFlags.O_NONBLOCK != 0 then none
  if keptOnPtyMaster launch descriptor then none
  keptTty? launch descriptor

def outputTty? (launch : Loader.Launch) : Option TtyId :=
  keptOutputTty? launch STDOUT_FILENO

def descriptorFile? (state : KernelState) (tid : Tid) (descriptor : DescriptorNumber) :
    Option OpenFile := do
  let task ← state.external.task? tid
  let table ← state.external.fileTable? task.fileTable
  let entry ← table.descriptors.get? descriptor
  state.external.openFiles.openFiles.get? entry.openFileId

inductive Endpoint where
  | tty (id : TtyId)
  | file (id : FileId)
  deriving DecidableEq, BEq

def Endpoint.toOpenTarget : Endpoint → OpenTarget
  | .tty id => .tty id
  | .file id => .file id

def Endpoint.Modeled (state : KernelState) : Endpoint → Prop
  | .tty id => (state.external.tty? id).isSome = true
  | .file id => ∃ metadata size pages,
      state.external.fileSystem.metadata.get? id = some metadata ∧ metadata.kind = .regular ∧
      Syscalls.Files.isDeviceNodeOrDevtmpfsFile metadata = false ∧
      state.external.fileSystem.contents.get? id = some (.known size pages)

def NullEndpoint (state : KernelState) (target : OpenTarget) : Prop :=
  ∃ node metadata, target = .driver (.null node) ∧
    state.external.fileSystem.metadata.get? node = some metadata

def RegularEndpoint (state : KernelState) (tid : Tid) (target : OpenTarget) : Prop :=
  ∃ file metadata, target = .file file ∧ Endpoint.Modeled state (.file file) ∧
    state.external.fileSystem.metadata.get? file = some metadata ∧
    Syscalls.Files.isDeviceNodeOrDevtmpfsFile metadata = false ∧
    softLimit? state tid RLIMIT_FSIZE = some (-1)

def OnExt4OrTmpfs (state : KernelState) (target : OpenTarget) : Prop :=
  ∃ file metadata, target = .file file ∧
    state.external.fileSystem.metadata.get? file = some metadata ∧
    (metadata.fileSystemType = some .ext4 ∨ metadata.fileSystemType = some .tmpfs)

def HeldTty (state : KernelState) (target : OpenTarget) : Prop :=
  ∃ id tty, target = .tty id ∧ state.external.tty? id = some tty

def OpenFileIdUnused (state : KernelState) (id : OpenFileId) : Prop :=
  state.external.openFiles.openFiles.get? id = none ∧
    ∀ tableId table, state.external.fileTable? tableId = some table →
      ∀ descriptor entry, table.descriptors.get? descriptor = some entry →
        entry.openFileId ≠ id

def FilePagesExclusive (state : KernelState) (file : FileId) : Prop :=
  ∀ size pages, state.external.fileSystem.contents.get? file = some (.known size pages) →
    (pages.toList.map (fun entry => entry.2)).Nodup ∧
      ∀ other contents, other ≠ file →
        state.external.fileSystem.contents.get? other = some contents →
        ∀ page ∈ pages.toList.map (fun entry => entry.2), page ∉ contents.pages

def FileContentsCanonical (state : KernelState) (file : FileId) : Prop :=
  ∀ size pages, state.external.fileSystem.contents.get? file = some (.known size pages) →
    ∀ position, size ≤ position →
      match pages.get? (position / BackingStore.pageSize) with
      | none => True
      | some page => state.external.backing.read page (position % BackingStore.pageSize) = 0

end LinuxUserPrelude
