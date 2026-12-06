import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Ioctl.Winsize

def fieldBits : Nat := 16

structure Size where
  rows : BitVec fieldBits
  columns : BitVec fieldBits
  xPixels : BitVec fieldBits
  yPixels : BitVec fieldBits
  deriving DecidableEq

def Size.encode (size : Size) : List UInt8 :=
  [size.rows, size.columns, size.xPixels, size.yPixels].flatMap fun field =>
    littleEndianBytes field.toNat (fieldBits / 8)

inductive Choice where
  | reported (size : Size) (count : Nat)
  | hungUp
  deriving DecidableEq

namespace Choice

def toAnswers : Choice → List Answer
  | .reported size count =>
    [.value size.rows.toNat, .value size.columns.toNat, .value size.xPixels.toNat,
      .value size.yPixels.toNat, .value count]
  | .hungUp => [.error Errno.EIO]

private def fieldOf (value : Nat) : SysM (BitVec fieldBits) :=
  if value < 2 ^ fieldBits then return BitVec.ofNat fieldBits value else throw (.input .invalid)

private def readField : SysM (BitVec fieldBits) := do
  let .value value ← readAnswer | throw (.input .invalid)
  fieldOf value

def read : SysM Choice := do
  match ← readAnswer with
  | .error error => if error = Errno.EIO then return .hungUp else throw (.input .invalid)
  | .value rows =>
    let size : Size := {
      rows := ← fieldOf rows, columns := ← readField, xPixels := ← readField
      yPixels := ← readField }
    let .value count ← readAnswer | throw (.input .invalid)
    return .reported size count
  | _ => throw (.input .invalid)

end Choice

def execute (argument : BitVec 64) : SysM (BitVec 64) := do
  match ← Choice.read with
  | .hungUp => return Errno.EIO.result
  | .reported size count =>
    return if ← writeUserBytesWithCount argument size.encode count (checkFullRange := true) then 0
      else Errno.EFAULT.result

end LinuxUser.Syscalls.Ioctl.Winsize
