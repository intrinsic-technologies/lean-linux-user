import LinuxUser.Ids
import LinuxUser.FileSystem.FileMetadata

namespace LinuxUser.Kvm

inductive Object where
  | system (node : FileId)
  | vm (id : KvmVmId)
  | vcpu (id : KvmVcpuId)
  deriving DecidableEq, BEq

def Object.isVmOrVcpu : Object → Bool
  | .system _ => false
  | .vm _ | .vcpu _ => true

end LinuxUser.Kvm
