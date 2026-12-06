import LinuxUser.Loader.Launch

namespace LinuxUser.Loader

def AT_NULL : Nat := 0
def AT_PHDR : Nat := 3
def AT_PHENT : Nat := 4
def AT_PHNUM : Nat := 5
def AT_PAGESZ : Nat := 6
def AT_BASE : Nat := 7
def AT_FLAGS : Nat := 8
def AT_ENTRY : Nat := 9
def AT_UID : Nat := 11
def AT_EUID : Nat := 12
def AT_GID : Nat := 13
def AT_EGID : Nat := 14
def AT_PLATFORM : Nat := 15
def AT_HWCAP : Nat := 16
def AT_CLKTCK : Nat := 17
def AT_SECURE : Nat := 23
def AT_RANDOM : Nat := 25
def AT_HWCAP2 : Nat := 26
def AT_RSEQ_FEATURE_SIZE : Nat := 27
def AT_RSEQ_ALIGN : Nat := 28
def AT_EXECFN : Nat := 31
def AT_MINSIGSTKSZ : Nat := 51

export LinuxUser (userHz)

def platformName : List UInt8 := "x86_64".toUTF8.toList

def word (value : Nat) : List UInt8 :=
  (List.range 8).map fun index => UInt8.ofNat (value >>> (8 * index))

def placeDown (top : Nat) (strings : List (List UInt8)) : List Nat × Nat :=
  strings.foldr (fun string (addresses, low) =>
    let address := low - (string.length + 1)
    (address :: addresses, address)) ([], top)

def phdrAddress (executable : Executable) : Nat :=
  executable.loads.foldl (fun address segment =>
    if segment.offset ≤ executable.phoff ∧ executable.phoff < segment.offset + segment.filesz then
      executable.phoff - segment.offset + segment.vaddr
    else address) 0

def auxv (executable : Executable) (launch : Launch) (bias random execfn platform : Nat)
    (interpreterBias : Nat := 0) :
    List (Nat × Nat) :=
  [(AT_MINSIGSTKSZ, launch.minSigStackSize), (AT_HWCAP, launch.hwcap), (AT_PAGESZ, pageSize),
    (AT_CLKTCK, LinuxUser.userHz), (AT_PHDR, add64 (phdrAddress executable) bias), (AT_PHENT, programHeaderSize),
    (AT_PHNUM, executable.phnum), (AT_BASE, interpreterBias), (AT_FLAGS, 0), (AT_ENTRY, add64 executable.entry bias),
    (AT_UID, launch.uid.toNat), (AT_EUID, launch.euid.toNat), (AT_GID, launch.gid.toNat),
    (AT_EGID, launch.egid.toNat),
    (AT_SECURE, if launch.secure then 1 else 0), (AT_RANDOM, random), (AT_HWCAP2, launch.hwcap2),
    (AT_EXECFN, execfn), (AT_PLATFORM, platform), (AT_RSEQ_FEATURE_SIZE, launch.rseqFeatureSize),
    (AT_RSEQ_ALIGN, launch.rseqAlign)]

structure Layout where
  arguments : List (List UInt8)
  top : Nat
  execfn : Nat
  envp : List Nat
  argv : List Nat
  low : Nat
  limit : Nat
  pointers : Nat
  platform : Nat
  random : Nat
  stackPointer : Nat
  table : List Nat
  extent : Nat
  bottom : Nat

def argumentLimit (stackLimit : Nat) : Nat :=
  max (min (stackLimitDefault / 4 * 3) (stackLimit / 4)) argMax

def argumentPointerBytes (argc envc : Nat) : Nat := 8 * (max argc 1 + envc)

def layout (executable : Executable) (input : Input) (launch : Launch) (choice : Choice) :
    Layout :=
  let arguments := if input.argv.isEmpty then [[]] else input.argv
  let top := choice.stackTop
  let execfn := top - 8 - (input.execfn.length + 1)
  let placedEnvp := placeDown execfn input.envp
  let placedArgv := placeDown placedEnvp.2 arguments
  let low := placedArgv.2
  let platform := (low - choice.stackAlign) / 16 * 16 - (platformName.length + 1)
  let random := platform - choice.random.length
  let interpreterBias := if executable.interpreterHeader.isSome then choice.interpreterBias.getD 0 else 0
  let vector := auxv executable launch (bias executable choice) random execfn platform interpreterBias
  let auxWords := vector.flatMap (fun (type, value) => [type, value]) ++ [AT_NULL, 0]
  let items := (arguments.length + 1) + (input.envp.length + 1) + 1
  let stackPointer := (random - 8 * auxWords.length - 8 * items) / 16 * 16
  let expanded := top - min (launch.execStackLimit / pageSize * pageSize)
    (top - pageStart low + stackExpand)
  { arguments, top, execfn, envp := placedEnvp.1, argv := placedArgv.1, low
    limit := argumentLimit launch.stackLimit
    pointers := argumentPointerBytes input.argv.length input.envp.length
    platform, random, stackPointer
    table := [arguments.length] ++ placedArgv.1 ++ [0] ++ placedEnvp.1 ++ [0] ++ auxWords
    extent := min expanded (pageStart low)
    bottom := min (min expanded (pageStart low)) (pageStart stackPointer) }

end LinuxUser.Loader
