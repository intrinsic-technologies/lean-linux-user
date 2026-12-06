import LinuxUser.Kvm.KernelData
import LinuxUser.Syscalls.Monad

namespace LinuxUser.Syscalls

def Stop.kvmVmMissing : Stop := .invariant "a KVM VM file names a VM the state does not hold"

def Stop.kvmVcpuMissing : Stop := .invariant "a KVM vCPU file names a vCPU the state does not hold"

def Stop.kvmVcpuVmMissing : Stop := .invariant "a KVM vCPU names a VM the state does not hold"

end LinuxUser.Syscalls

namespace LinuxUser.Kvm

open Syscalls

def vcpuMapping (id : KvmVcpuId) (request : MappingRequest) : SysM DriverMapping := do
  let kernel := (← get).kernel
  let some vcpu := kernel.kvmVcpu? id | throw (.gap "vCPU descriptor target is absent")
  let some vm := kernel.kvmVm? vcpu.vm | throw .kvmVcpuVmMissing
  return {
    pages := fun offset =>
      if offset == coalescedMmioPageOffset then vm.coalescedMmioPage else vcpu.firstPage + offset
    shapeGap? :=
      if request.offset != 0 || request.length != vcpuPagesSize || !request.sharedOnly then
        some "unsupported vCPU mmap shape"
      else none }

end LinuxUser.Kvm
