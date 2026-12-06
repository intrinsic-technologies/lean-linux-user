import LinuxUser.OpenFileRelease
import LinuxUser.Syscalls.Monad

namespace LinuxUser.KernelData

def allKvmReferenced (s : KernelData) : Bool :=
  s.openFiles.openFiles.toList.all (fun (id, openFile) => match openFile.target.testKvmObject with
    | .is object => !object.isVmOrVcpu || s.openFileHeld id
    | .isNot | .unknown => true) &&
  s.kvm.vms.toList.all fun (id, _) => s.kvmVmReferenced id

def destroyKvmVm (s : KernelData) (space : AddressSpaceId) (id : KvmVmId) (vm : Kvm.Vm)
    (slotsDeleted : Bool) : KernelData :=
  let s := match vm.apicTeardown? space with
    | some address => if slotsDeleted then s.unmapPages vm.space (address / pageSize) 1 else s
    | none => s
  { s with drivers.kvm := { s.kvm with
      vms := s.kvm.vms.erase id
      vcpus := s.kvm.vcpus.filter fun _ vcpu => vcpu.vm != id } }

def releaseKvmFiles (s : KernelData) : KernelData :=
  s.openFiles.openFiles.toList.foldl (fun s (id, openFile) => match openFile.target.testKvmObject with
    | .is (.vcpu _) =>
      if s.openFileHeld id then s else { s with openFiles := s.openFiles.erase id }
    | .is (.vm vmId) =>
      if s.openFileHeld id then s else
      let s := s.releaseKvmVmIrqfds vmId
      { s with openFiles := s.openFiles.erase id }
    | .is (.system _) | .isNot | .unknown => s) s

def kvmApicTeardowns (s : KernelData) (space : AddressSpaceId) : List KvmVmId :=
  s.kvm.vms.toList.filterMap fun (id, vm) =>
    if !s.kvmVmReferenced id && (vm.apicTeardown? space).isSome then some id else none

def releaseKvm (s : KernelData) (space : AddressSpaceId) (slotsDeleted : KvmVmId → Bool) :
    KernelData :=
  let s := s.releaseKvmFiles
  s.kvm.vms.toList.foldl (fun s (id, vm) =>
    if s.kvmVmReferenced id then s else s.destroyKvmVm space id vm (slotsDeleted id)) s

end LinuxUser.KernelData

namespace LinuxUser.Kvm

open Syscalls

inductive ApicSlotDeletion where
  | deleted
  | allocationFailed

namespace ApicSlotDeletion

def toAnswers : ApicSlotDeletion → List Answer
  | .deleted => [.ok]
  | .allocationFailed => [.error Errno.ENOMEM]

def read : SysM ApicSlotDeletion := do
  return if ← readSucceedsOr Errno.ENOMEM then .deleted else .allocationFailed

end ApicSlotDeletion

def releaseUnheld (space : AddressSpaceId) : SysM Unit := do
  let kernel := (← get).kernel
  let mut failed : List KvmVmId := []
  for id in kernel.releaseKvmFiles.kvmApicTeardowns space do
    if (← ApicSlotDeletion.read) matches .allocationFailed then failed := id :: failed
  setKernel (kernel.releaseKvm space fun id => !failed.contains id)

end LinuxUser.Kvm
