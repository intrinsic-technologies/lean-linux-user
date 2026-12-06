import LinuxUser.Syscalls.Time.Operations
import LinuxUser.Syscalls.UserMemory

namespace LinuxUser.Syscalls.Sysinfo

def number : BitVec 64 := 99

structure Arguments where
  info : BitVec 64

def Arguments.decode (raw : RawArguments) : Arguments := ⟨raw.arg1⟩

def size : Nat := 112

structure Choice where
  boottime : TimeSpec
  load1 : BitVec 64
  load5 : BitVec 64
  load15 : BitVec 64
  procs : BitVec 16
  totalram : BitVec 64
  freeram : BitVec 64
  sharedram : BitVec 64
  bufferram : BitVec 64
  totalswap : BitVec 64
  freeswap : BitVec 64
  count : Nat

namespace Choice

def toAnswers (choice : Choice) : List Answer :=
  [.value choice.boottime.seconds.toNat, .value choice.boottime.nanoseconds,
    .value choice.load1.toNat, .value choice.load5.toNat, .value choice.load15.toNat,
    .value choice.procs.toNat, .value choice.totalram.toNat, .value choice.freeram.toNat,
    .value choice.sharedram.toNat, .value choice.bufferram.toNat, .value choice.totalswap.toNat,
    .value choice.freeswap.toNat, .value choice.count]

def encode (choice : Choice) : List UInt8 :=
  let uptime := choice.boottime.seconds + (if choice.boottime.nanoseconds == 0 then 0 else 1)
  let inBytes :=
    (choice.totalram.toNat + choice.totalswap.toNat) * BackingStore.pageSize < 2 ^ 64
  let shift := if inBytes then 12 else 0
  let memUnit := if inBytes then 1 else BackingStore.pageSize
  ([uptime, choice.load1 <<< 5, choice.load5 <<< 5, choice.load15 <<< 5,
    choice.totalram <<< shift, choice.freeram <<< shift, choice.sharedram <<< shift,
    choice.bufferram <<< shift, choice.totalswap <<< shift, choice.freeswap <<< shift,
    choice.procs.setWidth 64, 0, 0, BitVec.ofNat 64 memUnit].flatMap fun word =>
      littleEndianBytes word.toNat 8)

private def readBits (width : Nat) : SysM (BitVec width) := do
  let .value value ← readAnswer | throw (.input .invalid)
  if value < 2 ^ width then return BitVec.ofNat width value else throw (.input .invalid)

def read : SysM Choice := do
  return {
    boottime := ← Time.readTime .boottime
    load1 := ← readBits 64
    load5 := ← readBits 64
    load15 := ← readBits 64
    procs := ← readBits 16
    totalram := ← readBits 64
    freeram := ← readBits 64
    sharedram := ← readBits 64
    bufferram := ← readBits 64
    totalswap := ← readBits 64
    freeswap := ← readBits 64
    count := ← do
      let .value count ← readAnswer | throw (.input .invalid)
      pure count }

end Choice

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let choice ← Choice.read
  return if ← writeUserBytesWithCount arguments.info choice.encode choice.count
      (checkFullRange := true) then 0
    else Errno.EFAULT.result

end LinuxUser.Syscalls.Sysinfo
