import LinuxUser.Syscalls.Clone

namespace LinuxUser.Syscalls.Fork

def number : BitVec 64 := 57

def execute : SysM (BitVec 64) :=
  Clone.execute ⟨BitVec.ofNat 32 Signal.SIGCHLD, 0, 0, 0, 0⟩

end LinuxUser.Syscalls.Fork
