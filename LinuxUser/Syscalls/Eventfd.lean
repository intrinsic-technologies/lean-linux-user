import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.UserMemory
import LinuxUser.Eventfd.Counter

namespace LinuxUser.Syscalls.Eventfd

def number : BitVec 64 := 284
def eventfd2Number : BitVec 64 := 290

def EFD_SEMAPHORE : BitVec 32 := 1
def EFD_NONBLOCK : BitVec 32 := Files.OpenFlags.O_NONBLOCK
def EFD_CLOEXEC : BitVec 32 := Files.OpenFlags.O_CLOEXEC

def create (count flags : BitVec 32) : SysM (BitVec 64) := do
  if flags &&& ~~~(EFD_SEMAPHORE ||| EFD_NONBLOCK ||| EFD_CLOEXEC) != 0 then
    return Errno.EINVAL.result
  let state : LinuxUser.Eventfd.State := {
    counter := count.setWidth 64
    semaphore := flags &&& EFD_SEMAPHORE != 0 }
  Files.createDescriptor (.eventfd state)
    (Files.OpenFlags.O_RDWR ||| (flags &&& (EFD_NONBLOCK ||| EFD_CLOEXEC)))

private def getCounter (file : OpenFileId) : SysM (OpenFile × LinuxUser.Eventfd.State) := do
  let some opened := (← get).kernel.openFiles.openFiles.get? file | throw .heldOpenFileMissing
  match opened.target.testEventfd with
  | .is state => return (opened, state)
  | .isNot | .unknown =>
    throw (.invariant "the open description a blocked eventfd call waits on is not an eventfd")

private def setCounter (file : OpenFileId) (opened : OpenFile)
    (state : LinuxUser.Eventfd.State) : SysM Unit :=
  modifyKernel fun kernel => { kernel with
    openFiles := kernel.openFiles.insert file { opened with target := .eventfd state } }

private def copyResult (buffer value : BitVec 64) : SysM Outcome := do
  return .returns <|
    if ← writeUserBytes buffer (littleEndianBytes value.toNat 8) then 8 else Errno.EFAULT.result

def interrupt (file : OpenFileId) (waits : LinuxUser.Eventfd.State → Bool) : SysM Outcome := do
  let (_, state) ← getCounter file
  if !waits state then throw (.input .invalid)
  return .returns Errno.ERESTARTSYS.result

private def readCounter (file : OpenFileId) (opened : OpenFile)
    (state : LinuxUser.Eventfd.State) (buffer : BitVec 64) : SysM Outcome := do
  if state.counter == 0 then return ← block (.eventfdRead file buffer)
  let value := state.readValue
  setCounter file opened { state with counter := state.counter - value }
  modifyKernel (·.notifyReady file (Poll.POLLOUT.setWidth 32))
  copyResult buffer value

def resumeRead (file : OpenFileId) (buffer : BitVec 64) : SysM Outcome := do
  let (opened, state) ← getCounter file
  readCounter file opened state buffer

def read (file : OpenFileId) (opened : OpenFile) (state : LinuxUser.Eventfd.State)
    (buffer count : BitVec 64) : SysM Outcome := do
  if count.toNat < 8 then return .returns Errno.EINVAL.result
  if state.counter == 0 && opened.hasFlag EFD_NONBLOCK then
    return .returns Errno.EAGAIN.result
  readCounter file opened state buffer

private def writeCounter (file : OpenFileId) (opened : OpenFile)
    (state : LinuxUser.Eventfd.State) (value : BitVec 64) : SysM Outcome := do
  if !state.canWrite value then return ← block (.eventfdWrite file value)
  modifyKernel (·.raiseEventfdCounter file opened { state with counter := state.counter + value })
  return .returns 8

def resumeWrite (file : OpenFileId) (value : BitVec 64) : SysM Outcome := do
  let (opened, state) ← getCounter file
  writeCounter file opened state value

def write (file : OpenFileId) (opened : OpenFile) (state : LinuxUser.Eventfd.State)
    (buffer count : BitVec 64) : SysM Outcome := do
  if count != 8 then return .returns Errno.EINVAL.result
  let some value ← readUser64 buffer | return .returns Errno.EFAULT.result
  if value.toNat == 2 ^ 64 - 1 then return .returns Errno.EINVAL.result
  if !state.canWrite value && opened.hasFlag EFD_NONBLOCK then
    return .returns Errno.EAGAIN.result
  writeCounter file opened state value

end LinuxUser.Syscalls.Eventfd
