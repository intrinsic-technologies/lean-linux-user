import LinuxUser.Syscalls.Files.FileOperations.Types
import LinuxUser.Syscalls.Files.Vfs
import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.Read.Targets
import LinuxUser.Syscalls.Files.Write.Targets
import LinuxUser.Syscalls.Files.Readv.Targets
import LinuxUser.Syscalls.Files.Writev.Targets
import LinuxUser.Syscalls.Files.Pread64.Targets
import LinuxUser.Syscalls.Files.Pwrite64.Targets
import LinuxUser.Driver.Operations
import LinuxUser.Syscalls.Eventfd
import LinuxUser.Syscalls.Timerfd
import LinuxUser.Syscalls.Pipe
import LinuxUser.Syscalls.Socket.Transfer
import LinuxUser.Syscalls.Ioctl.Termios
import LinuxUser.Syscalls.Ioctl.Winsize

namespace LinuxUser.Syscalls.Files.FileOperations

open LinuxUser.Poll

variable {kernel : KernelData} {table : FileTable}

def read (descriptor : DescriptorContext kernel table) (space : AddressSpace)
    (buffer count : BitVec 64) (access : ReadBuffer descriptor buffer.toNat count.toNat) :
    SysM Outcome :=
  match target : descriptor.openFile.target with
  | .file _ => Read.executeFile descriptor space buffer count
  | .tty ttyId => Read.executeTty descriptor ttyId target access.toReadAccess space buffer count
  | .eventfd state =>
    Eventfd.read descriptor.entry.openFileId descriptor.openFile state buffer count
  | .timerfd state =>
    Timerfd.read descriptor.entry.openFileId descriptor.openFile state buffer count
  | .pipe id => Pipe.read descriptor.entry.openFileId descriptor.openFile id buffer count
  | .driver driverFile => do
    let some method := driverFile.read? | DriverFile.transferGap "read"
    return .returns (← method {
      position := descriptor.openFile.offset, count := count.toNat,
      segments := [(buffer.toNat, count.toNat)] })
  | .socket _ => do
    if count == 0 then return .returns 0
    Socket.Transfer.receive
      (Socket.Stream.scalar descriptor.entry.openFileId
        (Socket.Message.effectiveFlags descriptor.openFile 0) buffer (min count.toNat maxRwCount))
  | .epoll _ | .external =>
    throw (.gap (descriptor.openFile.target.unmodeledTransferReason "read"))

def write (descriptor : DescriptorContext kernel table) (space : AddressSpace)
    (buffer count : BitVec 64) (access : WriteBuffer descriptor buffer.toNat count.toNat) :
    SysM Outcome :=
  match target : descriptor.openFile.target with
  | .file _ => Write.executeFile descriptor space buffer count
  | .tty ttyId => Write.executeTty descriptor ttyId target access.toWriteAccess space buffer count
  | .eventfd state =>
    Eventfd.write descriptor.entry.openFileId descriptor.openFile state buffer count
  | .pipe id => Pipe.write descriptor.entry.openFileId descriptor.openFile id buffer count
  | .driver driverFile => do
    let some method := driverFile.write? | DriverFile.transferGap "write"
    return .returns (← method {
      position := descriptor.openFile.offset, count := count.toNat,
      segments := [(buffer.toNat, count.toNat)] })
  | .socket _ =>
    Socket.Transfer.send
      (Socket.Stream.scalar descriptor.entry.openFileId
        (Socket.Message.effectiveFlags descriptor.openFile 0) buffer (min count.toNat maxRwCount))
  | .timerfd _ | .epoll _ | .external =>
    throw (.gap (descriptor.openFile.target.unmodeledTransferReason "write"))

def readv (descriptor : DescriptorContext kernel table) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32) : SysM Outcome :=
  match descriptor.openFile.target with
  | .file _ => Outcome.returns <$> Readv.executeFile descriptor space vector count
  | .driver driverFile => do
    let some method := driverFile.read? | DriverFile.transferGap "readv"
    let iovecs ← match ← importUserIovecs vector count.toNat with
      | .failed error => return .returns error.result
      | .empty => return .returns 0
      | .imported iovecs => pure iovecs
    return .returns (← method {
      position := descriptor.openFile.offset, count := iovecs.request
      segments := iovecs.buffers.map fun buffer => (buffer.address, buffer.length) })
  | .pipe id => Pipe.vector descriptor.entry.openFileId descriptor.openFile id vector count false
  | .socket _ =>
    Socket.Transfer.vector descriptor.entry.openFileId
      (Socket.Message.effectiveFlags descriptor.openFile 0) vector count false
  | .tty _ | .eventfd _ | .timerfd _ | .epoll _ | .external =>
    throw (.gap (descriptor.openFile.target.unmodeledTransferReason "readv"))

def writev (descriptor : DescriptorContext kernel table) (space : AddressSpace)
    (vector : BitVec 64) (count : BitVec 32) (access : WriteAccess descriptor) :
    SysM Outcome :=
  match target : descriptor.openFile.target with
  | .file _ => Outcome.returns <$> Writev.executeFile descriptor space vector count
  | .tty ttyId => Outcome.returns <$> Writev.executeTty descriptor ttyId target access space vector count
  | .driver driverFile => do
    let some method := driverFile.write? | DriverFile.transferGap "writev"
    let iovecs ← match ← importUserIovecs vector count.toNat with
      | .failed error => return .returns error.result
      | .empty => return .returns 0
      | .imported iovecs => pure iovecs
    return .returns (← method {
      position := descriptor.openFile.offset, count := iovecs.request
      segments := iovecs.buffers.map fun buffer => (buffer.address, buffer.length) })
  | .pipe id => Pipe.vector descriptor.entry.openFileId descriptor.openFile id vector count true
  | .socket _ =>
    Socket.Transfer.vector descriptor.entry.openFileId
      (Socket.Message.effectiveFlags descriptor.openFile 0) vector count true
  | .eventfd _ | .timerfd _ | .epoll _ | .external =>
    throw (.gap (descriptor.openFile.target.unmodeledTransferReason "writev"))

def pread (descriptor : DescriptorContext kernel table) (space : AddressSpace) (position : Nat)
    (buffer count : BitVec 64) : SysM (BitVec 64) :=
  match descriptor.openFile.target with
  | .file _ => Pread64.executeFile descriptor space position buffer count
  | .driver driverFile => do
    let some method := driverFile.read? | DriverFile.transferGap "pread64"
    method { position, count := count.toNat, segments := [(buffer.toNat, count.toNat)] }
  | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .external =>
    throw (.gap (descriptor.openFile.target.unmodeledTransferReason "pread64"))

def pwrite (descriptor : DescriptorContext kernel table) (space : AddressSpace) (position : Nat)
    (buffer count : BitVec 64) : SysM (BitVec 64) :=
  match descriptor.openFile.target with
  | .file _ => Pwrite64.executeFile descriptor space position buffer count
  | .driver driverFile => do
    let some method := driverFile.write? | DriverFile.transferGap "pwrite64"
    method { position, count := count.toNat, segments := [(buffer.toNat, count.toNat)] }
  | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .external =>
    throw (.gap (descriptor.openFile.target.unmodeledTransferReason "pwrite64"))

def fsync (call : String) (descriptor : DescriptorContext kernel table) :
    SysM (Except Errno FileMetadata) := do
  match descriptor.openFile.target with
  | .driver driverFile => return .error (← driverFile.fsync call)
  | .socket _ => return .error Errno.EINVAL
  | .file _ =>
    let some file := fileContext? kernel descriptor
      | throw (.gap s!"{call} file metadata is unknown")
    gapOnDeviceNodeOrDevtmpfsFile call file.metadata
    match file.metadata.kind with
    | .symbolicLink _ => throw (.gap s!"unsupported {call} file kind")
    | .device _ => deviceNodeGap call
    | .regular | .directory =>
      match file.metadata.fileSystemType with
      | none => throw (.gap s!"{call} filesystem type is unknown")
      | some type =>
        if (modeledImplementation type).isNone then
          throw (.gap s!"{call} filesystem is neither ext4 nor tmpfs")
        return .ok file.metadata
  | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .external =>
    throw (.gap s!"unsupported {call} target")

def fadviseAdmission (descriptor : DescriptorContext kernel table) : SysM (Option Errno) := do
  match descriptor.openFile.target with
  | .tty id =>
    match kernel.ttyRole? id with
    | some .ordinary | some .master | none => return none
  | .eventfd _ | .timerfd _ | .epoll _ | .socket _ | .driver _ => return none
  | .external => throw (.gap "fadvise64 target is outside the file model")
  | .pipe _ => return some Errno.ESPIPE
  | .file _ =>
    let some file := fileContext? kernel descriptor
      | throw (.gap "fadvise64 file metadata is unknown")
    gapOnDeviceNodeOrDevtmpfsFile "fadvise64" file.metadata
    match file.metadata.kind with
    | .symbolicLink _ => throw (.gap "unsupported fadvise64 file kind")
    | .device _ => deviceNodeGap "fadvise64"
    | .regular | .directory =>
      match file.metadata.fileSystemType with
      | none => throw (.gap "fadvise64 filesystem type is unknown")
      | some .hugetlbfs | some .other | some .devtmpfs =>
        throw (.gap "fadvise64 filesystem is neither ext4 nor tmpfs")
      | some .ext4 | some .tmpfs => return none

def pollReadiness (kernel : KernelData) (openFile : OpenFile) (filter : BitVec 16) :
    SysM PollReadiness := do
  match openFile.target with
  | .file file =>
    match kernel.fileSystem.metadata.get? file with
    | some metadata =>
      gapOnDeviceNodeOrDevtmpfsFile "poll" metadata
      match metadata.kind with
      | .regular | .directory => return .determined (DEFAULT_POLLMASK &&& filter)
      | .device _ => deviceNodeGap "poll"
      | .symbolicLink _ => throw (.gap "poll on a file kind without a modeled poll method")
    | none => throw (.gap "poll on a file whose metadata is unknown")
  | .tty tty =>
    if filter &&& writableMask != 0 then throw (.gap "poll interest in a tty's writability")
    let some tty := kernel.tty? tty | throw (.gap "poll tty target is absent")
    match tty.role with
    | .ordinary => return .determined (tty.readiness &&& filter)
    | .master => throw (.gap "poll on a pty master")
  | .eventfd state => return .determined (state.readiness &&& filter)
  | .timerfd state => return .determined (state.readiness &&& filter)
  | .pipe id =>
    let some pipe := kernel.pipe? id | throw (.gap "poll pipe target is absent")
    return .determined (pipe.readiness (decide openFile.Readable) (decide openFile.Writable)
      (kernel.pipeHasReader id) (kernel.pipeHasWriter id) &&& filter)
  | .driver driverFile =>
    match driverFile.pollMask kernel with
    | .error reason => throw (.gap reason)
    | .ok none => return .determined (DEFAULT_POLLMASK &&& filter)
    | .ok (some mask) => return .determined (mask &&& filter)
  | .epoll _ => throw (.gap "poll on an epoll descriptor")
  | .socket _ => throw (.gap "poll on a socket")
  | .external => return .chosen filter

def pollWaitQueues (openFile : OpenFile) : SysM Nat := do
  match openFile.target with
  | .eventfd _ | .timerfd _ | .external => return 1
  | .pipe _ =>
    return (if decide openFile.Readable then 1 else 0) +
      (if decide openFile.Writable then 1 else 0)
  | .tty id =>
    match (← get).kernel.ttyRole? id with
    | some .ordinary | some .master | none => return 2
  | .file _ | .epoll _ | .socket _ | .driver _ =>
    throw (.gap "poll wait queues of a target whose poll method is not modeled")

def epollReadiness (kernel : KernelData) (openFile : OpenFile) (events : BitVec 32) :
    Except String (BitVec 32) :=
  match openFile.target with
  | .eventfd state => .ok (state.readiness.setWidth 32)
  | .timerfd state => .ok (state.readiness.setWidth 32)
  | .tty id =>
    if events &&& writableMask.setWidth 32 != 0 then .error "epoll interest in a tty's writability"
    else match kernel.tty? id with
      | some tty => match tty.role with
        | .ordinary => .ok (tty.readiness.setWidth 32)
        | .master => .error "epoll interest on a pty master"
      | none => .error "epoll tty target is absent"
  | .epoll _ => .error "nested epoll interest"
  | .socket _ => .error "epoll interest in a socket"
  | .pipe id =>
    match kernel.pipe? id with
    | some pipe => .ok ((pipe.readiness (decide openFile.Readable) (decide openFile.Writable)
        (kernel.pipeHasReader id) (kernel.pipeHasWriter id)).setWidth 32)
    | none => .error "epoll pipe target is absent"
  | .file _ | .driver _ | .external =>
    .error "epoll interest in a target whose poll method is not modeled"

def epollAdmission (kernel : KernelData) (target : OpenTarget) : SysM (Option Errno) := do
  match target with
  | .file file =>
    let some metadata := kernel.fileSystem.metadata.get? file
      | throw (.gap "epoll_ctl on a file whose metadata is unknown")
    gapOnDeviceNodeOrDevtmpfsFile "epoll_ctl" metadata
  | .tty id =>
    match kernel.ttyRole? id with
    | some .master => throw (.gap "epoll_ctl on a pty master")
    | some .ordinary | none => pure ()
  | .socket _ => throw (.gap "epoll_ctl on a socket")
  | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .driver _ | .external => pure ()
  let outside : Stop := .gap "epoll_ctl on a target outside the model"
  match target.canPoll with
  | some false => return some Errno.EPERM
  | none => throw outside
  | some true =>
    match target with
    | .driver _ => throw (.gap "epoll_ctl on a driver file with a poll method")
    | .file _ | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ => return none
    | .external => throw outside

def ioctl (descriptor : DescriptorContext kernel table) (request argument : BitVec 64) :
    SysM Outcome := do
  match descriptor.openFile.target with
  | .driver driverFile =>
    if descriptor.openFile.hasFlag OpenFlags.O_PATH then return .returns Errno.EBADF.result
    driverFile.ioctl descriptor.openFile request argument
  | .file file =>
    if Ioctl.isTerminalQuery request && !descriptor.openFile.hasFlag OpenFlags.O_PATH &&
        refusesTerminalIoctls kernel.fileSystem file then
      return .returns Errno.ENOTTY.result
    throw (.gap "ioctl on a file outside the admitted TIOCGWINSZ, TCGETS and TCGETS2 profile")
  | .external => throw (.gap "ioctl on a descriptor outside the admitted device profile")
  | .tty id =>
    if !descriptor.openFile.hasFlag OpenFlags.O_PATH then
      if request == Ioctl.TIOCGWINSZ then
        match kernel.ttyRole? id with
        | some .ordinary | some .master | none =>
          return .returns (← Ioctl.Winsize.execute argument)
      if request == Ioctl.TCGETS then return .returns (← Ioctl.Termios.tcgets id argument)
      if request == Ioctl.TCSETS then return .returns (← Ioctl.Termios.tcsets id argument)
    throw (.gap "ioctl on a tty outside the admitted TIOCGWINSZ, TCGETS and TCSETS profile")
  | .eventfd _ =>
    throw (.gap "ioctl on an eventfd outside the admitted KVM profile")
  | .timerfd _ => throw (.gap "ioctl on a timerfd")
  | .pipe _ =>
    if Ioctl.isTerminalQuery request && !descriptor.openFile.hasFlag OpenFlags.O_PATH then
      return .returns Errno.ENOTTY.result
    throw (.gap "ioctl on a pipe outside the admitted TIOCGWINSZ, TCGETS and TCGETS2 profile")
  | .socket _ => throw (.gap "ioctl on a socket")
  | .epoll _ => throw (.gap "ioctl on an epoll descriptor outside the admitted KVM profile")

def llseekRoute (descriptor : DescriptorContext kernel table) : SeekRoute :=
  match descriptor.openFile.target with
  | .file _ => .file
  | .driver driverFile => .method driverFile.llseek
  | .tty id => match kernel.ttyRole? id with
    | some .ordinary | some .master | none => .error Errno.ESPIPE
  | .pipe _ | .socket _ => .error Errno.ESPIPE
  | .eventfd _ | .timerfd _ | .epoll _ | .external => .gap "unsupported lseek target"

def mmapRoute (descriptor : DescriptorContext kernel table) : MappingRoute :=
  match descriptor.openFile.target with
  | .file file => .file file
  | .driver driverFile => .method driverFile.mapping
  | .tty _ | .eventfd _ | .timerfd _ | .pipe _ | .epoll _ | .socket _ | .external =>
    .gap "mmap of a descriptor outside the file model"

end LinuxUser.Syscalls.Files.FileOperations
