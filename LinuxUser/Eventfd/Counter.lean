import LinuxUser.Driver.Eventfd

namespace LinuxUser.KernelData

def raiseEventfdCounter (s : KernelData) (openFileId : OpenFileId) (openFile : OpenFile)
    (state : Eventfd.State) : KernelData :=
  let s := { s with openFiles := s.openFiles.insert openFileId {
    openFile with target := .eventfd state } }
  if s.driverWaitsOnEventfd openFileId then s.driverTakesEventfdWake openFileId
  else s.notifyReady openFileId Epoll.EPOLLIN

def signalEventfd (s : KernelData) (openFileId : OpenFileId) (count : Nat) : KernelData :=
  if count == 0 then s else
  match s.openFiles.openFiles.get? openFileId with
  | some openFile => match openFile.target.testEventfd with
    | .is state =>
      let added := if s.driverWaitsOnEventfd openFileId then 1 else count
      let counter := BitVec.ofNat 64 (min (state.counter.toNat + added) (BitVec.allOnes 64).toNat)
      s.raiseEventfdCounter openFileId openFile { state with counter }
    | .isNot | .unknown => s
  | none => s

end LinuxUser.KernelData
