import LinuxUser.Syscalls.Socket.Vsock

namespace LinuxUser.Syscalls.Socket.Connect

open Files

def number : BitVec 64 := 42

structure Arguments where
  fd : BitVec 32
  address : BitVec 64
  length : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments :=
  ⟨raw.arg1.setWidth 32, raw.arg2, raw.arg3.setWidth 32⟩

def execute (args : Arguments) : SysM Outcome := do
  let some (file, opened) ← openDescription? args.fd | return .returns Errno.EBADF.result
  if args.length.toInt < 0 || args.length.toNat > sockaddrStorageSize then
    return .returns Errno.EINVAL.result
  let some bytes ← readUserBytes args.address args.length.toNat | return .returns Errno.EFAULT.result
  if !bytes.isEmpty then
    if let some error ← readErrorAnswer? [.ENOMEM] then return .returns error.result
  match ← socketFromFile opened with
  | .error error => return .returns error.result
  | .ok (id, client) =>
    match client.protocolState with
    | .vsock state => Vsock.connect file id client state bytes (opened.hasFlag OpenFlags.O_NONBLOCK)

end LinuxUser.Syscalls.Socket.Connect
