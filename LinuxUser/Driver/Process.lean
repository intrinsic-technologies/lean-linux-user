import LinuxUser.Kvm.KernelData

namespace LinuxUser

inductive ProcessTransition where
  | fork
  | execve (space : AddressSpaceId)
  | exit (after : KernelData)

def KernelData.driverLeavesUnspecified (s : KernelData) : ProcessTransition → Bool
  | .fork => !s.kvm.vms.isEmpty
  | .execve space => s.kvm.vms.toList.any fun (_, vm) => vm.space == space
  | .exit after => s.kvm.vms.toList.any fun (id, _) =>
    s.kvmVmReferenced id && !after.kvmVmReferenced id

end LinuxUser
