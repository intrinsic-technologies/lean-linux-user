import LinuxUser.Memory.AddressSpace
import LinuxUser.Syscalls.Memory.Range

namespace LinuxUser.Loader

def pageSize : Nat := BackingStore.pageSize

def pageStart (address : Nat) : Nat := address / pageSize * pageSize

def pageAlign (address : Nat) : Nat := (address + pageSize - 1) / pageSize * pageSize

def wordModulus : Nat := 2 ^ 64

def add64 (a b : Nat) : Nat := (a + b) % wordModulus

def taskSize : Nat := Syscalls.Memory.Range.taskSize

def stackRandomPages : Nat := 0x3fffff

def stackExpand : Nat := 0x20000

def stackLimitDefault : Nat := 0x800000

def argMax : Nat := 0x20000

def maxArgStrlen : Nat := 0x20000

def maxArgStrings : Nat := (BitVec.intMax 32).toNat

def elfEtDynBase : Nat := taskSize / 3 * 2

def programHeaderSize : Nat := 56

def ET_EXEC : Nat := 2

def ET_DYN : Nat := 3

def EM_X86_64 : Nat := 62

def PF_X : Nat := 1
def PF_W : Nat := 2
def PF_R : Nat := 4

structure LoadSegment where
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat := 0

structure InterpreterPathRange where
  offset : Nat
  size : Nat

def LoadSegment.permissions (segment : LoadSegment) : AddressSpace.Permissions where
  read := segment.flags &&& PF_R != 0
  write := segment.flags &&& PF_W != 0
  execute := segment.flags &&& PF_X != 0

structure Executable where
  size : Nat
  byte : Nat → UInt8
  mappedByte : Nat → UInt8 := byte
  type : Nat
  machine : Nat
  entry : Nat
  phoff : Nat
  phnum : Nat
  loads : List LoadSegment
  interpreterHeader : Option InterpreterPathRange := none
  executableStack : Bool

structure Interpreter where
  file : FileId
  elf : Executable

def Executable.isPie (executable : Executable) : Bool := executable.type == ET_DYN

def Executable.isStaticPie (executable : Executable) : Bool :=
  executable.isPie && executable.interpreterHeader.isNone

def LoadSegment.pages (segment : LoadSegment) : Nat × Nat :=
  (pageStart segment.vaddr, pageAlign (segment.vaddr + segment.memsz))

def LoadSegment.installedPages (segment : LoadSegment) : Nat × Nat :=
  if segment.memsz = 0 then (0, 0) else segment.pages

def Executable.maximumAlignment (executable : Executable) : Nat :=
  pageAlign (executable.loads.foldl (fun alignment segment =>
    if segment.align ≠ 0 ∧ segment.align &&& (segment.align - 1) = 0 then max alignment segment.align
    else alignment) 0)

def Executable.alignment (executable : Executable) : Nat :=
  max pageSize executable.maximumAlignment

def Executable.mappingStart (executable : Executable) : Nat :=
  executable.loads.head?.elim 0 fun first =>
    executable.loads.foldl (fun low segment => min low (pageStart segment.vaddr)) (pageStart first.vaddr)

def Executable.mappingEnd (executable : Executable) : Nat :=
  executable.loads.foldl (fun high segment => max high (segment.vaddr + segment.memsz)) 0

def Executable.mappingSize (executable : Executable) : Nat :=
  executable.mappingEnd - executable.mappingStart

def LoadSegment.fileRegionEnd (segment : LoadSegment) : Nat :=
  if segment.filesz = 0 then pageStart segment.vaddr
  else pageAlign (segment.vaddr + segment.filesz)

def LoadSegment.bssEnd (segment : LoadSegment) : Nat := pageAlign (segment.vaddr + segment.memsz)

def LoadSegment.shift (segment : LoadSegment) (bias : Nat) : LoadSegment :=
  { segment with vaddr := add64 segment.vaddr bias }

end LinuxUser.Loader
