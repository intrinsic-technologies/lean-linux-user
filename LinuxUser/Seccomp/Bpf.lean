namespace LinuxUser.Seccomp.Bpf

structure Instruction where
  code : UInt16
  jt : UInt8
  jf : UInt8
  k : UInt32
  deriving DecidableEq, Inhabited

abbrev Program := Array Instruction

def BPF_MAXINSNS : Nat := 4096
def BPF_MEMWORDS : Nat := 16

@[match_pattern] abbrev LD_IMM : UInt16 := 0x00
@[match_pattern] abbrev LD_W_ABS : UInt16 := 0x20
@[match_pattern] abbrev LD_H_ABS : UInt16 := 0x28
@[match_pattern] abbrev LD_B_ABS : UInt16 := 0x30
@[match_pattern] abbrev LD_W_IND : UInt16 := 0x40
@[match_pattern] abbrev LD_H_IND : UInt16 := 0x48
@[match_pattern] abbrev LD_B_IND : UInt16 := 0x50
@[match_pattern] abbrev LD_MEM : UInt16 := 0x60
@[match_pattern] abbrev LD_W_LEN : UInt16 := 0x80
@[match_pattern] abbrev LDX_IMM : UInt16 := 0x01
@[match_pattern] abbrev LDX_MEM : UInt16 := 0x61
@[match_pattern] abbrev LDX_W_LEN : UInt16 := 0x81
@[match_pattern] abbrev LDX_B_MSH : UInt16 := 0xb1
@[match_pattern] abbrev ST : UInt16 := 0x02
@[match_pattern] abbrev STX : UInt16 := 0x03

@[match_pattern] abbrev ADD_K : UInt16 := 0x04
@[match_pattern] abbrev ADD_X : UInt16 := 0x0c
@[match_pattern] abbrev SUB_K : UInt16 := 0x14
@[match_pattern] abbrev SUB_X : UInt16 := 0x1c
@[match_pattern] abbrev MUL_K : UInt16 := 0x24
@[match_pattern] abbrev MUL_X : UInt16 := 0x2c
@[match_pattern] abbrev DIV_K : UInt16 := 0x34
@[match_pattern] abbrev DIV_X : UInt16 := 0x3c
@[match_pattern] abbrev OR_K : UInt16 := 0x44
@[match_pattern] abbrev OR_X : UInt16 := 0x4c
@[match_pattern] abbrev AND_K : UInt16 := 0x54
@[match_pattern] abbrev AND_X : UInt16 := 0x5c
@[match_pattern] abbrev LSH_K : UInt16 := 0x64
@[match_pattern] abbrev LSH_X : UInt16 := 0x6c
@[match_pattern] abbrev RSH_K : UInt16 := 0x74
@[match_pattern] abbrev RSH_X : UInt16 := 0x7c
@[match_pattern] abbrev NEG : UInt16 := 0x84
@[match_pattern] abbrev MOD_K : UInt16 := 0x94
@[match_pattern] abbrev MOD_X : UInt16 := 0x9c
@[match_pattern] abbrev XOR_K : UInt16 := 0xa4
@[match_pattern] abbrev XOR_X : UInt16 := 0xac

@[match_pattern] abbrev JA : UInt16 := 0x05
@[match_pattern] abbrev JEQ_K : UInt16 := 0x15
@[match_pattern] abbrev JEQ_X : UInt16 := 0x1d
@[match_pattern] abbrev JGT_K : UInt16 := 0x25
@[match_pattern] abbrev JGT_X : UInt16 := 0x2d
@[match_pattern] abbrev JGE_K : UInt16 := 0x35
@[match_pattern] abbrev JGE_X : UInt16 := 0x3d
@[match_pattern] abbrev JSET_K : UInt16 := 0x45
@[match_pattern] abbrev JSET_X : UInt16 := 0x4d

@[match_pattern] abbrev RET_K : UInt16 := 0x06
@[match_pattern] abbrev RET_A : UInt16 := 0x16
@[match_pattern] abbrev TAX : UInt16 := 0x07
@[match_pattern] abbrev TXA : UInt16 := 0x87

def conditionalJumps : List UInt16 :=
  [JEQ_K, JEQ_X, JGT_K, JGT_X, JGE_K, JGE_X, JSET_K, JSET_X]

def classicCodes : List UInt16 :=
  [ADD_K, ADD_X, SUB_K, SUB_X, MUL_K, MUL_X, DIV_K, DIV_X, MOD_K, MOD_X, AND_K, AND_X,
    OR_K, OR_X, XOR_K, XOR_X, LSH_K, LSH_X, RSH_K, RSH_X, NEG,
    LD_W_ABS, LD_H_ABS, LD_B_ABS, LD_W_LEN, LD_W_IND, LD_H_IND, LD_B_IND, LD_IMM, LD_MEM,
    LDX_W_LEN, LDX_B_MSH, LDX_IMM, LDX_MEM, ST, STX, TAX, TXA, RET_K, RET_A, JA] ++
    conditionalJumps

def seccompCodes : List UInt16 :=
  [ADD_K, ADD_X, SUB_K, SUB_X, MUL_K, MUL_X, DIV_K, DIV_X, AND_K, AND_X,
    OR_K, OR_X, XOR_K, XOR_X, LSH_K, LSH_X, RSH_K, RSH_X, NEG,
    LD_W_ABS, LD_W_LEN, LD_IMM, LD_MEM, LDX_W_LEN, LDX_IMM, LDX_MEM, ST, STX, TAX, TXA,
    RET_K, RET_A, JA] ++ conditionalJumps

def decode (bytes : List UInt8) : Program :=
  let bytes := bytes.toArray
  (Array.range (bytes.size / 8)).map fun i =>
    let byte (j : Nat) : UInt8 := bytes[8 * i + j]!
    { code := (byte 0).toUInt16 ||| (byte 1).toUInt16 <<< 8
      jt := byte 2
      jf := byte 3
      k := (byte 4).toUInt32 ||| (byte 5).toUInt32 <<< 8 ||| (byte 6).toUInt32 <<< 16 |||
        (byte 7).toUInt32 <<< 24 }

def ancillary (k : UInt32) : Bool :=
  k ≥ 0xffff_f000 && k - 0xffff_f000 < 64 && k % 4 == 0

private def wordBits : Nat := 32
private def wordSignBit : UInt32 := UInt32.ofNat (2 ^ (wordBits - 1))

def classicInstructionValid (length pc : Nat) (i : Instruction) : Bool :=
  classicCodes.contains i.code &&
    match i.code with
    | DIV_K | MOD_K => i.k != 0
    | LSH_K | RSH_K => i.k.toNat < wordBits
    | LD_MEM | LDX_MEM | ST | STX => i.k.toNat < BPF_MEMWORDS
    | JA => i.k.toNat < length - pc - 1
    | LD_W_ABS | LD_H_ABS | LD_B_ABS => i.k < 0xffff_f000 || ancillary i.k
    | code =>
      !conditionalJumps.contains code ||
        (pc + i.jt.toNat + 1 < length && pc + i.jf.toNat + 1 < length)

def classicValid (program : Program) : Bool :=
  program.size ≤ BPF_MAXINSNS &&
    (program.zipIdx.all fun (i, pc) => classicInstructionValid program.size pc i) &&
    program.back?.any fun last => last.code == RET_K || last.code == RET_A

def loadStoreValid (program : Program) : Bool := Id.run do
  let mut masks : Array UInt16 := Array.replicate program.size 0xffff
  let mut valid : UInt16 := 0
  for (i, pc) in program.zipIdx do
    valid := valid &&& masks.getD pc 0xffff
    let bit := (1 : UInt16) <<< i.k.toUInt16
    match i.code with
    | ST | STX => valid := valid ||| bit
    | LD_MEM | LDX_MEM => if valid &&& bit == 0 then return false
    | JA =>
      masks := masks.modify (pc + 1 + i.k.toNat) (· &&& valid)
      valid := 0xffff
    | code =>
      if conditionalJumps.contains code then
        masks := (masks.modify (pc + 1 + i.jt.toNat) (· &&& valid)).modify
          (pc + 1 + i.jf.toNat) (· &&& valid)
        valid := 0xffff
  return true

private def wordBytes : Nat := 4
def dataWords : Nat := 16
private def dataBytes : Nat := wordBytes * dataWords

def seccompValid (program : Program) : Bool :=
  program.all fun i => seccompCodes.contains i.code &&
    (i.code != LD_W_ABS || (i.k.toNat < dataBytes && i.k.toNat % wordBytes == 0))

def programValid (program : Program) : Bool :=
  classicValid program && loadStoreValid program && seccompValid program

abbrev Data := Vector UInt32 dataWords

abbrev Scratch := Vector UInt32 BPF_MEMWORDS

inductive Operand where
  | k (value : UInt32)
  | x
  deriving DecidableEq, Inhabited

def Operand.value (x : UInt32) : Operand → UInt32
  | .k value => value
  | .x => x

inductive BinaryOp where
  | add | sub | mul | div | or | and | xor
  deriving DecidableEq, Inhabited

inductive ShiftAmount where
  | k (bits : Fin wordBits)
  | x
  deriving DecidableEq, Inhabited

inductive Comparison where
  | eq | gt | ge | set
  deriving DecidableEq, Inhabited

def Comparison.holds (a operand : UInt32) : Comparison → Bool
  | .eq => a == operand
  | .gt => a > operand
  | .ge => a ≥ operand
  | .set => a &&& operand != 0

inductive ReturnValue where
  | k (value : UInt32)
  | a
  deriving DecidableEq, Inhabited

def ReturnValue.eval (a : UInt32) : ReturnValue → UInt32
  | .k value => value
  | .a => a

inductive DecodedInstruction where
  | loadConstant (k : UInt32)
  | loadData (word : Fin dataWords)
  | loadLength
  | loadScratch (index : Fin BPF_MEMWORDS)
  | loadXConstant (k : UInt32)
  | loadXLength
  | loadXScratch (index : Fin BPF_MEMWORDS)
  | store (index : Fin BPF_MEMWORDS)
  | storeX (index : Fin BPF_MEMWORDS)
  | copyAToX
  | copyXToA
  | binary (op : BinaryOp) (operand : Operand)
  | shiftLeft (amount : ShiftAmount)
  | shiftRight (amount : ShiftAmount)
  | negate
  | jump (offset : UInt32)
  | jumpIf (comparison : Comparison) (operand : Operand) (ifTrue ifFalse : UInt8)
  | ret (source : ReturnValue)
  deriving DecidableEq, Inhabited

structure Filter where
  body : Array DecodedInstruction
  last : ReturnValue
  blinded : Bool := false
  deriving DecidableEq, Inhabited

def DecodedInstruction.ofInstruction? (i : Instruction) : Option DecodedInstruction :=
  let k := i.k
  let decodeScratch (op : Fin BPF_MEMWORDS → DecodedInstruction) : Option DecodedInstruction :=
    if h : k.toNat < BPF_MEMWORDS then some (op ⟨k.toNat, h⟩) else none
  let shift (op : ShiftAmount → DecodedInstruction) : Option DecodedInstruction :=
    if h : k.toNat < wordBits then some (op (.k ⟨k.toNat, h⟩)) else none
  let conditional (comparison : Comparison) (operand : Operand) : Option DecodedInstruction :=
    some (.jumpIf comparison operand i.jt i.jf)
  match i.code with
  | LD_IMM => some (.loadConstant k)
  | LD_W_ABS =>
    let word := k.toNat / wordBytes
    if h : k.toNat % wordBytes = 0 ∧ word < dataWords then some (.loadData ⟨word, h.2⟩) else none
  | LD_W_LEN => some .loadLength
  | LD_MEM => decodeScratch .loadScratch
  | LDX_IMM => some (.loadXConstant k)
  | LDX_W_LEN => some .loadXLength
  | LDX_MEM => decodeScratch .loadXScratch
  | ST => decodeScratch .store
  | STX => decodeScratch .storeX
  | TAX => some .copyAToX
  | TXA => some .copyXToA
  | ADD_K => some (.binary .add (.k k))
  | ADD_X => some (.binary .add .x)
  | SUB_K => some (.binary .sub (.k k))
  | SUB_X => some (.binary .sub .x)
  | MUL_K => some (.binary .mul (.k k))
  | MUL_X => some (.binary .mul .x)
  | DIV_K => if k == 0 then none else some (.binary .div (.k k))
  | DIV_X => some (.binary .div .x)
  | OR_K => some (.binary .or (.k k))
  | OR_X => some (.binary .or .x)
  | AND_K => some (.binary .and (.k k))
  | AND_X => some (.binary .and .x)
  | XOR_K => some (.binary .xor (.k k))
  | XOR_X => some (.binary .xor .x)
  | LSH_K => shift .shiftLeft
  | LSH_X => some (.shiftLeft .x)
  | RSH_K => shift .shiftRight
  | RSH_X => some (.shiftRight .x)
  | NEG => some .negate
  | JA => some (.jump k)
  | JEQ_K => conditional .eq (.k k)
  | JEQ_X => conditional .eq .x
  | JGT_K => conditional .gt (.k k)
  | JGT_X => conditional .gt .x
  | JGE_K => conditional .ge (.k k)
  | JGE_X => conditional .ge .x
  | JSET_K => conditional .set (.k k)
  | JSET_X => conditional .set .x
  | RET_K => some (.ret (.k k))
  | RET_A => some (.ret .a)
  | _ => none

def Filter.ofProgram? (program : Program) : Option Filter := do
  guard (programValid program)
  let instructions ← program.mapM DecodedInstruction.ofInstruction?
  let some (.ret last) := instructions.back? | none
  return { body := instructions.pop, last }

def Filter.convertedLength (filter : Filter) : Nat :=
  let cost : DecodedInstruction → Nat
    | .binary .div .x => 5
    | .ret (.k _) => 2
    | .jumpIf comparison operand ifTrue ifFalse =>
      let move := match operand with
        | .k value => if value ≥ wordSignBit then 1 else 0
        | .x => 0
      move + if ifFalse == 0 || (ifTrue == 0 && comparison != .set) then 1 else 2
    | _ => 1
  filter.body.foldl (fun total instruction => total + cost instruction) (3 + cost (.ret filter.last))

def Filter.blindedLength (filter : Filter) : Nat :=
  let constant (value : UInt32) := if value == 0 then 1 else 3
  let cost : DecodedInstruction → Nat
    | .loadConstant k | .loadXConstant k => constant k
    | .loadLength | .loadXLength => 3
    | .binary .div .x => 7
    | .binary _ (.k _) => 3
    | .ret (.k value) => constant value + 1
    | .jumpIf comparison operand ifTrue ifFalse =>
      let extra := match operand with
        | .k value => if value ≥ wordSignBit then 3 else 2
        | .x => 0
      extra + if ifFalse == 0 || (ifTrue == 0 && comparison != .set) then 1 else 2
    | _ => 1
  filter.body.foldl (fun total instruction => total + cost instruction) (3 + cost (.ret filter.last))

def Filter.countedLength (filter : Filter) : Nat :=
  if filter.blinded then filter.blindedLength else filter.convertedLength

def BinaryOp.apply (a operand : UInt32) : BinaryOp → Option UInt32
  | .add => some (a + operand)
  | .sub => some (a - operand)
  | .mul => some (a * operand)
  | .div => if operand == 0 then none else some (a / operand)
  | .or => some (a ||| operand)
  | .and => some (a &&& operand)
  | .xor => some (a ^^^ operand)

def ShiftAmount.bits (x : UInt32) : ShiftAmount → UInt32
  | .k bits => UInt32.ofNat bits.val
  | .x => x &&& UInt32.ofNat (wordBits - 1)

def Filter.runFrom (filter : Filter) (data : Data) :
    Nat → Nat → UInt32 → UInt32 → Scratch → UInt32
  | 0, _, a, _, _ => filter.last.eval a
  | fuel + 1, pc, a, x, scratch =>
    match filter.body[pc]? with
    | none => filter.last.eval a
    | some instruction =>
      let next := filter.runFrom data fuel (pc + 1)
      let skip (count : Nat) := filter.runFrom data fuel (pc + 1 + count) a x scratch
      match instruction with
      | .loadConstant k => next k x scratch
      | .loadData word => next (data.get word) x scratch
      | .loadLength => next (UInt32.ofNat dataBytes) x scratch
      | .loadScratch index => next (scratch.get index) x scratch
      | .loadXConstant k => next a k scratch
      | .loadXLength => next a (UInt32.ofNat dataBytes) scratch
      | .loadXScratch index => next a (scratch.get index) scratch
      | .store index => next a x (scratch.set index.val a index.isLt)
      | .storeX index => next a x (scratch.set index.val x index.isLt)
      | .copyAToX => next a a scratch
      | .copyXToA => next x x scratch
      | .binary op operand =>
        match op.apply a (operand.value x) with
        | some result => next result x scratch
        | none => 0
      | .shiftLeft amount => next (a <<< amount.bits x) x scratch
      | .shiftRight amount => next (a >>> amount.bits x) x scratch
      | .negate => next (0 - a) x scratch
      | .jump offset => skip offset.toNat
      | .jumpIf comparison operand ifTrue ifFalse =>
        skip (if comparison.holds a (operand.value x) then ifTrue else ifFalse).toNat
      | .ret source => source.eval a

def Filter.run (filter : Filter) (data : Data) : UInt32 :=
  filter.runFrom data filter.body.size 0 0 0 (Vector.replicate BPF_MEMWORDS 0)

end LinuxUser.Seccomp.Bpf
