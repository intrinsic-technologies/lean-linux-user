import LinuxUser.Syscalls.Memory.Mlock

namespace LinuxUser.Syscalls.Memory.Munlock

def number : BitVec 64 := 150

def effect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (arguments : Mlock.Arguments)
    (choice : RangeChoice (Mlock.walked space arguments) Errno.notListedYet) :
    Option Effect :=
  if arguments.wraps then some (.returning Errno.EINVAL.result kernel)
  else if arguments.pages == 0 then some (.returning 0 kernel)
  else (Mlock.walk kernel spaceId space arguments false choice).map fun (kernel, error) =>
    .returning ((error.map (·.result)).getD 0) kernel

def execute (arguments : Mlock.Arguments) : SysM (BitVec 64) := do
  let task ← getCurrentTask
  let space ← getAddressSpace
  let kernel := (← get).kernel
  let some result := effect kernel task.space space arguments
      (← RangeChoice.read (Mlock.walked space arguments) Errno.notListedYet)
    | throw (.input .invalid)
  applyEffect result

end LinuxUser.Syscalls.Memory.Munlock
