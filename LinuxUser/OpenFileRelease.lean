import LinuxUser.Driver.Release

namespace LinuxUser.KernelData

def openFileHeld (s : KernelData) (id : OpenFileId) : Bool :=
  s.openFileHeldByDescriptorOrWait id || s.openFileHeldByDriver id

def dropUnopenedPipes (s : KernelData) : KernelData :=
  { s with pipes := s.pipes.filter fun id pipe =>
      pipe.externalReaders != 0 ||
      s.openFiles.openFiles.toList.any fun (_, openFile) => match openFile.target.testPipe with
        | .is pipe => pipe == id
        | .isNot | .unknown => false }

def openFileWatchedByScanningEpoll (s : KernelData) (file : OpenFileId) : Bool :=
  s.openFiles.openFiles.toList.any fun (_, opened) =>
    match opened.target.testEpoll with
    | .is state => state.scan.isSome && state.watches file
    | .isNot | .unknown => false

def pipeReleaseGap? (s : KernelData) (file : OpenFileId) : Option String :=
  if s.openFileHeld file then none else
  match s.openFiles.openFiles.get? file with
  | some opened =>
    match opened.target.testPipe with
    | .is _ =>
      if !opened.hasFlag Syscalls.Files.OpenFlags.O_PATH && s.openFileWatchedByScanningEpoll file then
        some "closing a pipe end while an epoll watching it is mid-delivery"
      else none
    | .isNot | .unknown => none
  | none => none

def releaseOpenFile (s : KernelData) (file : OpenFileId) : KernelData :=
  if s.openFileHeld file then s else
  let released := s.openFiles.openFiles.get? file
  let s := (s.releaseDriverFile file).releaseDriverReferences file
  let s := { s with openFiles := s.openFiles.erase file }
  let s := match released with
    | some opened =>
      match opened.target.testPipe with
      | .is id =>
        if opened.hasFlag Syscalls.Files.OpenFlags.O_PATH ||
            s.pipeHasReader id == s.pipeHasWriter id then s
        else
          (s.notifyPipeReaders id Epoll.anyEvents).notifyPipeWriters id Epoll.anyEvents
      | .isNot | .unknown => s
    | none => s
  let s := match released.map (·.target.testSocket) with
    | some (.is id) => { s with sockets.sockets := s.sockets.sockets.erase id }
    | some .isNot | some .unknown | none => s
  s.dropUnopenedPipes

def releaseOpenFileChecked (s : KernelData) (file : OpenFileId) : Except String KernelData := do
  if let some reason := s.pipeReleaseGap? file then
    throw reason
  return s.releaseOpenFile file

end LinuxUser.KernelData
