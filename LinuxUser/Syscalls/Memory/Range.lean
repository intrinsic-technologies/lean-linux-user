import LinuxUser.Memory.AddressSpace

namespace LinuxUser.Syscalls.Memory.Range

def taskSize : Nat := AddressSpace.userAddressLimit

def lowestTagBit : Nat := 57

def untagMaskU57 : BitVec 64 := ~~~(0x3F#64 <<< lowestTagBit)

def pageCount (length : BitVec 64) : Nat := BackingStore.pageCount length.toNat

def byteLength (length : BitVec 64) : Nat :=
  pageCount length * BackingStore.pageSize

def fileMapOverflows (maxSize offset length : Nat) : Bool :=
  maxSize < length || (maxSize - length) / BackingStore.pageSize < offset / BackingStore.pageSize

end LinuxUser.Syscalls.Memory.Range
