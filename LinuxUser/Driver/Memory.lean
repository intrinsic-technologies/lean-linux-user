import LinuxUser.Kvm.KernelData

namespace LinuxUser.KernelData

def driverProtects (kernel : KernelData) (space : AddressSpaceId) (address length : Nat) : Bool :=
  kernel.kvm.apicOverlaps space address length

def driverHoldsPage (kernel : KernelData) (page : BackingStore.PageId) : Bool :=
  kernel.kvm.holdsPage page

def withDriverPages (kernel : KernelData) (pages : Std.TreeSet BackingStore.PageId) :
    Std.TreeSet BackingStore.PageId :=
  kernel.kvm.vms.foldl (fun pages _ vm => pages.insert vm.coalescedMmioPage) pages

end LinuxUser.KernelData
