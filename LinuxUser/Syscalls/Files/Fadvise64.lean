import LinuxUser.Syscalls.Files.FileOperations

namespace LinuxUser.Syscalls.Files.Fadvise64

def number : BitVec 64 := 221

structure Arguments where
  descriptor : BitVec 32
  length : BitVec 64
  advice : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  length := raw.arg3
  advice := raw.arg4.setWidth 32

namespace Arguments

def POSIX_FADV_NORMAL : BitVec 32 := 0
def POSIX_FADV_RANDOM : BitVec 32 := 1
def POSIX_FADV_SEQUENTIAL : BitVec 32 := 2
def POSIX_FADV_WILLNEED : BitVec 32 := 3
def POSIX_FADV_DONTNEED : BitVec 32 := 4
def POSIX_FADV_NOREUSE : BitVec 32 := 5

def advices : List (BitVec 32) :=
  [POSIX_FADV_NORMAL, POSIX_FADV_RANDOM, POSIX_FADV_SEQUENTIAL, POSIX_FADV_WILLNEED,
    POSIX_FADV_DONTNEED, POSIX_FADV_NOREUSE]

end Arguments

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let some descriptor ← descriptorContext? kernel (← getFileTable) arguments.descriptor.toNat
    | return Errno.EBADF.result
  if descriptor.openFile.hasFlag OpenFlags.O_PATH then return Errno.EBADF.result
  if let some error ← FileOperations.fadviseAdmission descriptor then return error.result
  if arguments.length.msb || !Arguments.advices.contains arguments.advice then
    return Errno.EINVAL.result
  return 0

end LinuxUser.Syscalls.Files.Fadvise64
