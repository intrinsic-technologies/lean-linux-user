namespace LinuxUser.Machine

structure Opcode where
  map : Nat
  byte : UInt8
  modrm : Option UInt8
  repz : Bool

def legacyPrefixes : List UInt8 :=
  [0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65, 0x66, 0x67, 0xf0, 0xf2, 0xf3]

def isPrefix (b : UInt8) : Bool := legacyPrefixes.contains b || (0x40 ≤ b && b ≤ 0x4f)

def skipPrefixes (fetch : Nat → Option UInt8) (va : Nat) (repz : Bool) : Nat → Option (Nat × Bool)
  | 0 => none
  | fuel + 1 => do
    let b ← fetch va
    if isPrefix b then skipPrefixes fetch (va + 1) (repz || b == 0xf3) fuel else some (va, repz)

def opcodeAt (fetch : Nat → Option UInt8) (rip : Nat) : Option Opcode := do
  let (va, repz) ← skipPrefixes fetch rip false 15
  let b ← fetch va
  let at_ (map va : Nat) : Option Opcode := do
    return { map, byte := ← fetch va, modrm := fetch (va + 1), repz }
  if b == 0x0f then
    let b1 ← fetch (va + 1)
    if b1 == 0x38 then at_ 2 (va + 2) else if b1 == 0x3a then at_ 3 (va + 2) else at_ 1 (va + 1)
  else if b == 0xc5 then at_ 1 (va + 2)
  else if b == 0xc4 then at_ ((← fetch (va + 1)).toNat % 32) (va + 3)
  else if b == 0x62 then at_ ((← fetch (va + 1)).toNat % 8) (va + 4)
  else at_ 0 va

def Opcode.refusal (op : Opcode) : Option String :=
  let modrm := op.modrm.getD 0
  let reg := modrm.toNat / 8 % 8
  let register := modrm.toNat / 64 = 3
  if op.map = 1 then
    if op.byte == 0x01 && op.modrm.isSome && reg = 0 && !register then
      some "SGDT, whose base Linux randomizes per processor"
    else if op.byte == 0x01 && op.modrm == some 0xf9 then
      some "RDTSCP, whose TSC_AUX is the running processor"
    else if op.byte == 0x03 then some "LSL, which reveals the running processor"
    else if op.byte == 0xc7 && op.repz && op.modrm.isSome && reg = 7 && register then
      some "RDPID, whose TSC_AUX is the running processor"
    else if [0x2b, 0xc3, 0xe7, 0xf7].contains op.byte then some "a non-temporal store"
    else none
  else if op.map = 2 && (op.byte == 0xf8 || op.byte == 0xf9) then some "a direct store"
  else none

def refusal (fetch : Nat → Option UInt8) (rip : BitVec 64) : Option String :=
  (opcodeAt fetch rip.toNat).bind (·.refusal)

end LinuxUser.Machine
