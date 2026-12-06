import LinuxUser.FileSystem.FileMetadata

namespace LinuxUser

def capabilityCount : Nat := 41

abbrev Capability := Fin capabilityCount

namespace Capability

def chown : Capability := ⟨0, by decide⟩
def dacOverride : Capability := ⟨1, by decide⟩
def dacReadSearch : Capability := ⟨2, by decide⟩
def fowner : Capability := ⟨3, by decide⟩
def fsetid : Capability := ⟨4, by decide⟩
def kill : Capability := ⟨5, by decide⟩
def setgid : Capability := ⟨6, by decide⟩
def setuid : Capability := ⟨7, by decide⟩
def ipcLock : Capability := ⟨14, by decide⟩
def sysRawio : Capability := ⟨17, by decide⟩
def sysAdmin : Capability := ⟨21, by decide⟩
def sysNice : Capability := ⟨23, by decide⟩
def sysResource : Capability := ⟨24, by decide⟩
def bpf : Capability := ⟨39, by decide⟩

end Capability

abbrev IdMap := List (UInt32 × Nat)

def IdMap.initial : IdMap := [(0, UInt32.size - 1)]

def IdMap.containsId (ranges : IdMap) (id : UInt32) : Bool :=
  ranges.any fun (first, count) => first ≤ id && id.toNat < first.toNat + count

inductive ProcessLimitFlag where
  | clear
  | possible
  deriving DecidableEq

abbrev CapabilityMask := BitVec capabilityCount

structure Capabilities where
  bits : CapabilityMask := 0
  setuidKnown : Bool := false
  setgidKnown : Bool := false
  deriving DecidableEq

namespace Capabilities

def ofMask (bits : CapabilityMask) : Capabilities := ⟨bits, true, true⟩
def empty : Capabilities := ofMask 0
def full : Capabilities := ofMask (BitVec.allOnes capabilityCount)

def has (s : Capabilities) (cap : Capability) : Bool := s.bits.getLsbD cap.val

def set (s : Capabilities) (cap : Capability) (on : Bool := true) : Capabilities :=
  let bit : CapabilityMask := 1 <<< cap.val
  { bits := if on then s.bits ||| bit else s.bits &&& ~~~bit
    setuidKnown := s.setuidKnown || cap == Capability.setuid
    setgidKnown := s.setgidKnown || cap == Capability.setgid }

def ofList (caps : List Capability) : Capabilities :=
  caps.foldl (fun s cap => s.set cap) ({} : Capabilities)

def subset (sub sup : Capabilities) : Bool := sub.bits &&& ~~~sup.bits == 0

def chown (s : Capabilities) : Bool := s.has Capability.chown
def dacOverride (s : Capabilities) : Bool := s.has Capability.dacOverride
def dacReadSearch (s : Capabilities) : Bool := s.has Capability.dacReadSearch
def fowner (s : Capabilities) : Bool := s.has Capability.fowner
def fsetid (s : Capabilities) : Bool := s.has Capability.fsetid
def kill (s : Capabilities) : Bool := s.has Capability.kill
def setgid (s : Capabilities) : Option Bool :=
  if s.setgidKnown then some (s.has Capability.setgid) else none
def setuid (s : Capabilities) : Option Bool :=
  if s.setuidKnown then some (s.has Capability.setuid) else none
def ipcLock (s : Capabilities) : Bool := s.has Capability.ipcLock
def sysRawio (s : Capabilities) : Bool := s.has Capability.sysRawio
def sysAdmin (s : Capabilities) : Bool := s.has Capability.sysAdmin
def sysNice (s : Capabilities) : Bool := s.has Capability.sysNice
def sysResource (s : Capabilities) : Bool := s.has Capability.sysResource
def bpf (s : Capabilities) : Bool := s.has Capability.bpf

def bpfCapable (s : Capabilities) : Bool := s.bpf || s.sysAdmin

end Capabilities

structure Credentials where
  uid : UserId := 0
  euid : UserId := 0
  suid : UserId := euid
  gid : GroupId := 0
  egid : GroupId := 0
  sgid : Option GroupId := none
  fsuid : UserId
  fsgid : GroupId
  supplementaryGroups : List GroupId := []
  capabilities : Capabilities := {}
  permittedCapabilities : Capabilities := capabilities
  ambientCapabilities : Capabilities := .empty
  inheritableCapabilities : Capabilities := .empty
  boundingCapabilities : Capabilities := .full
  keepCaps : Bool := false
  processLimitFlag : ProcessLimitFlag := .clear
  noSetuidFixup : Bool := false
  deriving DecidableEq

abbrev Credentials.effectiveCapabilities (c : Credentials) : Capabilities := c.capabilities

def Credentials.initCred : Credentials :=
  { fsuid := 0, fsgid := 0, sgid := some 0, capabilities := .full }

def Credentials.fixSetuid (old new : Credentials) : Credentials := Id.run do
  if old.noSetuidFixup then return new
  let lostRoot := (old.uid == 0 || old.euid == 0 || old.suid == 0) &&
    new.uid != 0 && new.euid != 0 && new.suid != 0
  let c := if lostRoot then { new with ambientCapabilities := .empty } else new
  let c := if lostRoot && !old.keepCaps then
    { c with capabilities := .empty, permittedCapabilities := .empty } else c
  if old.euid == 0 && c.euid != 0 then return { c with capabilities := .empty }
  if old.euid != 0 && c.euid == 0 then return { c with capabilities := c.permittedCapabilities }
  return c

end LinuxUser
