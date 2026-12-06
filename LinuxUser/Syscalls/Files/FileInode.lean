import LinuxUser.Syscalls.Files.StatResult
import LinuxUser.Syscalls.Files.Descriptor

namespace LinuxUser.Syscalls.Files.FileInode

variable {table : FileTable}

inductive DescriptorFile where
  | found (file : StatResult.FoundFile)
  | failed (error : Errno)
  | gap (reason : String)

def DescriptorFile.ofDescriptor (kernel : KernelData) (table : FileTable) (descriptor : Nat) :
    DescriptorFile :=
  match table.descriptors.get? descriptor with
  | none => .failed Errno.EBADF
  | some entry =>
    match kernel.openFiles.openFiles.get? entry.openFileId with
    | none => .failed Errno.EBADF
    | some openFile =>
      let node? : Option FileId := match openFile.target with
        | .file file => some file
        | .driver driverFile => driverFile.node?
        | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .external => none
      match node? with
      | none => .gap "descriptor target is outside the file model"
      | some file =>
        match kernel.fileSystem.metadata.get? file with
        | none => .gap "descriptor metadata is unknown"
        | some metadata => .found ⟨file, metadata⟩

def descriptorFile (kernel : KernelData) (table : FileTable) (descriptor : Nat) :
    SysM (Except Errno StatResult.FoundFile) :=
  match DescriptorFile.ofDescriptor kernel table descriptor with
  | .found file => return .ok file
  | .failed error => return .error error
  | .gap reason => throw (.gap reason)

def reportDescriptor (kernel : KernelData) (table : FileTable) (descriptor buffer : Nat) :
    SysM (BitVec 64) := do
  let some context ← descriptorContext? kernel table descriptor | return Errno.EBADF.result
  match context.openFile.target with
  | .tty id =>
    let some tty := kernel.tty? id | throw MissingFact.fstatTtyNode.stop
    match tty.role with
    | .ordinary | .master =>
      let node ← tty.node.require .fstatTtyNode
      StatResult.reportTracked kernel (.ofTtyNode node) buffer
  | .pipe id =>
    let some pipe := kernel.pipe? id | throw MissingFact.fstatPipeNode.stop
    let node ← pipe.node.require .fstatPipeNode
    StatResult.reportTracked kernel (.ofPipeNode node) buffer
  | .socket _ => throw (.gap "stat of a socket")
  | .file _ | .eventfd _ | .timerfd _ | .epoll _ | .driver _ | .external =>
    match ← descriptorFile kernel table descriptor with
    | .error error => return error.result
    | .ok found => StatResult.effect kernel (← StatResult.Choice.read kernel found buffer)

def attributesFile (call : String) (kernel : KernelData) (target : OpenTarget) :
    SysM (FileId × FileMetadata) :=
  match target with
  | .file file =>
    match kernel.fileSystem.metadata.get? file with
    | some metadata => return (file, metadata)
    | none => throw (.gap s!"{call} file metadata is unknown")
  | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .driver _ | .external =>
    throw (.gap s!"unsupported {call} target")

def seals (kernel : KernelData) (descriptor : DescriptorContext kernel table) :
    Except String (Option (FileId × BitVec 32 × FileMetadata)) :=
  match descriptor.openFile.target with
  | .external => .error "fcntl seal command outside the file model"
  | .tty id => match kernel.ttyRole? id with
    | some .ordinary | some .master | none => .ok none
  | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .driver _ => .ok none
  | .file file =>
    match kernel.fileSystem.metadata.get? file with
    | none => .error "fcntl seal command on a file without metadata"
    | some metadata =>
      if isDeviceNodeOrDevtmpfsFile metadata then
        .error "fcntl seal command on a device node or another devtmpfs file"
      else match metadata.fileSystemType.bind modeledImplementation with
        | none => .error "fcntl seal command on an unknown or unsupported filesystem"
        | some implementation =>
          if !implementation.takesSeals then .ok none
          else match metadata.seals.recorded.requireExcept .fcntlSeals with
          | .error fact => .error fact.reason
          | .ok recorded => .ok (some (file, recorded, metadata))

def appendOnly (kernel : KernelData) (descriptor : DescriptorContext kernel table) : Bool :=
  let inode? : Option FileId := match descriptor.openFile.target with
    | .file file => some file
    | .driver driverFile => driverFile.node?
    | .tty id => match kernel.ttyRole? id with
      | some .ordinary | some .master | none => none
    | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .external => none
  (inode?.bind kernel.fileSystem.metadata.get?).any (·.appendOnly)

def pathNoExec (kernel : KernelData) (descriptor : DescriptorContext kernel table) : Bool :=
  match descriptor.openFile.target with
  | .file file => (kernel.fileSystem.metadata.get? file).any (·.noExecMount)
  | .driver driverFile => match driverFile.node? with
    | some node => (kernel.fileSystem.metadata.get? node).any (·.noExecMount)
    | none => true
  | .tty id => match kernel.ttyRole? id with
    | some .ordinary | some .master | none => false
  | .socket _ => true
  | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .external => false

end LinuxUser.Syscalls.Files.FileInode
