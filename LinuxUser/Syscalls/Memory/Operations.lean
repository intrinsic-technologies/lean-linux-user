import LinuxUser.Syscalls.Monad
import LinuxUser.Syscalls.Memory.Range

namespace LinuxUser.Syscalls.Memory

def PROT_READ : BitVec 64 := 0x1
def PROT_WRITE : BitVec 64 := 0x2
def PROT_EXEC : BitVec 64 := 0x4

def protectionPermissions (protection : BitVec 64) : AddressSpace.Permissions where
  read := protection &&& PROT_READ != 0
  write := protection &&& PROT_WRITE != 0
  execute := protection &&& PROT_EXEC != 0

def mappedPrefix (space : AddressSpace) (start count : Nat)
    (allowed : AddressSpace.Mapping → Bool := fun _ => true) : Nat :=
  space.mappings.foldl (fun found page mapping =>
    if page == start + found && found < count && allowed mapping then found + 1 else found) 0

def withinOneVma? (space : AddressSpace) (start count : Nat) : Option Bool :=
  if mappedPrefix space start count != count then some false
  else
    let boundaries := space.regions.toList.filter fun (page, _) => start < page && page < start + count
    let separate := boundaries.any fun (page, region) =>
      (space.regions.getEntryLT? page).all fun (_, left) => !left.mayMerge region
    if separate then some false else if boundaries.isEmpty then some true else none

def onlyAnonymous (space : AddressSpace) (start count : Nat) : Bool :=
  space.mappings.toList.all fun (page, mapping) =>
    page < start || start + count ≤ page || mapping.kind.anonymous

def anyStackPage (space : AddressSpace) (start count : Nat)
    (p : AddressSpace.Mapping → Bool := fun _ => true) : Bool :=
  space.mappings.toList.any fun (page, mapping) =>
    start ≤ page && page < start + count && mapping.growsDown && p mapping

inductive RangeChoice (limit : Nat) (mayFailWith : Errno → Bool) where
  | complete
  | failed (error : Errno) (processed : { pages : Nat // pages ≤ limit })
      (allowed : mayFailWith error = true)

def RangeChoice.toAnswers {limit : Nat} {mayFailWith : Errno → Bool} :
    RangeChoice limit mayFailWith → List Answer
  | .complete => [.value 0]
  | .failed error processed _ => [.error error, .value processed.val]

def RangeChoice.read (limit : Nat) (mayFailWith : Errno → Bool) :
    SysM (RangeChoice limit mayFailWith) := do
  match ← readAnswer with
  | .value 0 => return .complete
  | .error error =>
    match ← readAnswer with
    | .value pages =>
      if within : pages ≤ limit then
        if allowed : mayFailWith error = true then return .failed error ⟨pages, within⟩ allowed
        else throw (.input .invalid)
      else throw (.input .invalid)
    | _ => throw (.input .invalid)
  | _ => throw (.input .invalid)

end LinuxUser.Syscalls.Memory
