import Lean

open Lean

def allowedAxioms : NameSet := .ofList [``propext, ``Quot.sound, ``Classical.choice]

def csimpAllowed : NameSet := .ofList [
  `Nat.pow_eq_powImpl, `Nat.instNatPowNat_eq_instNatPowNatImpl,
  `Nat.shiftLeft_eq_shiftLeftImpl, `Nat.instShiftLeft_eq_instShiftLeftImpl,
  `BitVec.ofNat_eq_ofNatImpl, `BitVec.instOfNat_eq_instOfNatImpl,
  `BitVec.allOnes_eq_allOnesImpl, `BitVec.extractLsb'_eq_extractLsb'Impl,
  `BitVec.add_eq_addImpl, `BitVec.sub_eq_subImpl, `BitVec.not_eq_notImpl,
  `BitVec.ofInt_eq_ofIntImpl, `BitVec.toInt_eq_toIntImpl, `BitVec.instAdd_eq_instAddImpl,
  `BitVec.instSub_eq_instSubImpl, `BitVec.instComplement_eq_instComplementImpl]

def libraries : List Name := [`X86, `Prelude, `Elf, `LinuxUser, `LinuxUserPrelude]

def compiledAllowed : NameSet := {}

def planted : List Name := []

def references (env : Environment) (c : Name) : Array Name :=
  let used (e : Expr) := e.getUsedConstants
  match env.find? c with
  | some (.axiomInfo v) | some (.ctorInfo v) | some (.recInfo v) => used v.type
  | some (.defnInfo v) => used v.type ++ used v.value
  | some (.thmInfo v) => used v.type ++ used v.value
  | some (.opaqueInfo v) => used v.type ++ used v.value
  | some (.inductInfo v) => used v.type ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

partial def chain (parent : Std.HashMap Name Name) (c : Name) (acc : List Name := []) : List Name :=
  match parent[c]? with
  | some p => if acc.contains p || p == c then c :: acc else chain parent p (c :: acc)
  | none => c :: acc

def axiomsOf (env : Environment) (roots : Array Name) : Array (Name × List Name) := Id.run do
  let rootSet : NameSet := .ofArray roots
  let mut parent : Std.HashMap Name Name := {}
  let mut visited := rootSet
  let mut stack := roots
  let mut axioms : Array Name := #[]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if env.find? c matches some (.axiomInfo _) then
      axioms := axioms.push c
    for d in references env c do
      if !visited.contains d then
        visited := visited.insert d
        parent := parent.insert d c
        stack := stack.push d
      else if rootSet.contains d && d != c && !parent.contains d then
        parent := parent.insert d c
  return axioms.map fun a => (a, chain parent a)

def csimpTheorems (env : Environment) (modules : Array ModuleIdx) : Array Name := Id.run do
  let mut theorems := #[]
  for i in modules do
    for entry in Compiler.CSimp.ext.ext.getModuleEntries env i do
      match entry with
      | .global e | .scoped _ e => theorems := theorems.push e.thmName
  return theorems

def localCsimp (text : String) : Bool :=
  (text.splitOn "csimp").dropLast.any fun before =>
    let words := (before.map fun c => if c == '[' || c == ',' then ' ' else c).splitOn " "
      |>.flatMap (·.splitOn "\n") |>.filter (· != "")
    words.getLast? == some "local"

def toolchainCtorIdx (env : Environment) (ind : Name) : Bool := Id.run do
  let some (.inductInfo indInfo) := env.find? ind | return false
  let ctorIdx := Name.mkStr ind "ctorIdx"
  let impl := Name.mkStr ctorIdx "_impl"
  let some (.defnInfo spec) := env.find? ctorIdx | return false
  let some (.defnInfo implInfo) := env.find? impl | return false
  unless Compiler.getImplementedBy? env ctorIdx == some impl && spec.safety == .safe &&
      implInfo.safety == .unsafe && implInfo.type == spec.type do
    return false
  let implBody := implInfo.value.getLambdaBody
  unless implBody.isAppOfArity ``getObjTagNat 2 && implBody.appArg! == .bvar 0 do return false
  let body := spec.value.getLambdaBody
  let args := body.getAppArgs
  unless body.getAppFn.isConstOf (mkCasesOnName ind) && args.size > indInfo.numCtors do
    return false
  unless args[args.size - indInfo.numCtors - 1]! == .bvar 0 do return false
  return (List.range indInfo.numCtors).all fun i =>
    args[args.size - indInfo.numCtors + i]!.getLambdaBody == mkRawNatLit i

def compiledOverride (env : Environment) (c : Name) (info : ConstantInfo) : Option String :=
  if match c with
    | .str (.str ind "ctorIdx") "_impl" | .str ind "ctorIdx" => toolchainCtorIdx env ind
    | _ => false
  then none
  else if let some impl := Compiler.getImplementedBy? env c then some s!"implemented by {impl}"
  else if isExtern env c then some "extern"
  else if info.isUnsafe then some "unsafe"
  else if c matches .str _ "_unsafe_rec" then none
  else if info.isPartial then some "partial"
  else if info matches .opaqueInfo _ then some "opaque or partial"
  else none

def main (args : List String) : IO UInt32 := do
  let (flags, modules) := args.partition (·.startsWith "-")
  let replay := "-replay" ∈ flags
  let rootsOnly := "-roots" ∈ flags
  if modules.isEmpty || flags.any (fun flag => flag != "-replay" && flag != "-roots") then
    IO.eprintln "usage: check_trust.lean [-replay] [-roots] MODULE..."
    return 2
  let sysroot ← findSysroot
  initSearchPath sysroot
  let toolchain := (sysroot / "lib" / "lean").toString
  let env ← importModules (modules.toArray.map ({ module := ·.toName })) {}
  let mut checked : Array ModuleIdx := #[]
  let mut toolchainImports : Array Import := #[]
  for module in env.header.moduleNames, i in [:env.header.moduleNames.size] do
    if (← findOLean module).toString.startsWith toolchain then
      toolchainImports := toolchainImports.push { module }
    else
      checked := checked.push i
  let named : NameSet := .ofList (modules.map String.toName)
  let audited := checked.filter fun i =>
    !rootsOnly || named.contains env.header.moduleNames[i]! ||
      libraries.any (·.isPrefixOf env.header.moduleNames[i]!)
  let roots := audited.flatMap (env.header.moduleData[·]!.constNames) |>.filter fun c =>
    !planted.any (·.isPrefixOf (privateToUserName? c |>.getD c))
  let mut failed := false

  let axioms := axiomsOf env roots
  let forbidden := axioms.filter (!allowedAxioms.contains ·.1)
  for (a, path) in forbidden do
    IO.eprintln s!"forbidden axiom {a}: {" → ".intercalate (path.map toString)}"
  failed := failed || !forbidden.isEmpty

  let csimp := csimpTheorems env audited
  for thm in csimp.filter (!csimpAllowed.contains ·) do
    IO.eprintln s!"@[csimp] {thm} is not a manual override in csimpAllowed"
    failed := true
  for thm in csimpAllowed.toList.filter (!csimp.contains ·) do
    IO.eprintln s!"csimpAllowed lists {thm}, which is not a @[csimp] theorem of the checked modules"
    failed := true

  let mut compiledChecked := 0
  for i in checked do
    unless libraries.any (·.isPrefixOf env.header.moduleNames[i]!) do continue
    for c in env.header.moduleData[i]!.constNames do
      compiledChecked := compiledChecked + 1
      if compiledAllowed.contains c then continue
      let some info := env.find? c | continue
      if let some reason := compiledOverride env c info then
        IO.eprintln s!"compiled code of {c} is not checked against its definition: {reason}"
        failed := true
  let sources : SearchPath := System.SearchPath.parse ((← IO.getEnv "LEAN_SRC_PATH").getD "")
  for i in audited do
    let module := env.header.moduleNames[i]!
    match ← sources.findModuleWithExt "lean" module with
    | none =>
      IO.eprintln s!"no source of {module} in LEAN_SRC_PATH"
      failed := true
    | some file =>
      if localCsimp (← IO.FS.readFile file) then
        IO.eprintln s!"{file} applies a local @[csimp], which the environment does not record"
        failed := true
  for c in compiledAllowed.toList.filter (env.find? · |>.isNone) do
    IO.eprintln s!"compiledAllowed lists {c}, which the checked modules do not declare"
    failed := true

  if replay then
    let base ← importModules toolchainImports {}
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for i in checked do
      let data := env.header.moduleData[i]!
      for c in data.constNames, info in data.constants do
        constants := constants.insert c info
    try
      discard <| base.toKernelEnv.replay constants
    catch e =>
      IO.eprintln s!"kernel replay failed: {e}"
      failed := true

  if failed then return 1
  let names := (axioms.map (·.1)).qsort (·.toString < ·.toString)
  IO.println s!"{roots.size} constants of {audited.size} audited modules: axioms {names}, \
    {csimp.size} manual @[csimp] overrides, compiled code of {compiledChecked} library constants\
    {if replay then s!", all {checked.size} imported modules replayed in the kernel" else ""}"
  return 0
