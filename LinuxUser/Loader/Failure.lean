import LinuxUser.KernelState
import LinuxUser.Loader.Layout
import LinuxUser.Syscalls.Files.PathCopy
import LinuxUser.Syscalls.Files.Limits

namespace LinuxUser.Loader

inductive Failure where
  | refused (errno : Nat) (reason : String)
  | killed (reason : String)
  | unsupported (reason : String)

def maxProgramHeaderBytes : Nat := 65536

def validProgramHeaderCount (count : Nat) : Bool :=
  0 < count ∧ count * programHeaderSize ≤ maxProgramHeaderBytes

def failsIf (condition : Bool) (failure : Failure) : Option Failure :=
  if condition then some failure else none

def segmentFailure (executable : Executable) (launch : Launch) (bias : Nat) (segment : LoadSegment) :
    Option Failure :=
  [failsIf (segment.filesz ≠ 0 ∧ segment.vaddr % pageSize ≠ segment.offset % pageSize)
      (.killed "a segment's file offset and address differ within a page (vm_mmap)"),
    failsIf (segment.filesz ≠ 0 ∧ executable.size < segment.offset + segment.filesz)
      (.unsupported "a segment's file data runs past the end of the file"),
    failsIf (segment.memsz ≠ 0 ∧ !launch.rawio ∧
        pageStart (add64 segment.vaddr bias) < launch.dacMmapMinAddr)
      (.killed "a segment is below vm.mmap_min_addr (cap_mmap_addr)"),
    failsIf (segment.filesz ≠ 0 ∧ Syscalls.Memory.Range.fileMapOverflows Syscalls.Files.maxFileOffset
        (segment.offset - segment.vaddr % pageSize) (pageAlign (segment.filesz + segment.vaddr % pageSize)))
      (.killed "a segment's file pages pass the largest file offset (file_mmap_ok)"),
    failsIf (!(segment.vaddr < taskSize ∧ segment.filesz ≤ segment.memsz ∧
        segment.vaddr + segment.memsz ≤ taskSize))
      (.killed "a segment does not fit below TASK_SIZE (load_elf_binary)")].findSome? id

def hostFailure (host : Host) : Option Failure :=
  [failsIf host.vdso (.unsupported "Linux maps the vDSO"),
    failsIf host.compatBrk (.unsupported "Linux is built with CONFIG_COMPAT_BRK"),
    failsIf host.legacyLayout (.unsupported "vm.legacy_va_layout is set"),
    failsIf (host.personality ≠ 0) (.unsupported "a personality flag other than ADDR_NO_RANDOMIZE"),
    failsIf host.binfmtMisc (.unsupported "a binfmt_misc entry matches the file"),
    failsIf (!host.mappable) (.unsupported "the file's file system cannot map it"),
    failsIf (host.overcommit = 2) (.unsupported "vm.overcommit_memory is 2"),
    failsIf (OvercommitMode.ofSetting? host.overcommit).isNone
      (.unsupported "vm.overcommit_memory is not 0, 1 or 2"),
    failsIf (BpfJitHardening.ofSetting? host.bpfJitHarden).isNone
      (.unsupported "net.core.bpf_jit_harden is not 0, 1 or 2"),
    failsIf (host.nsmMinor.any fun minor => !Driver.validDynamicMinor minor)
      (.unsupported "invalid dynamic NSM misc minor"),
    failsIf (!host.rseq) (.unsupported "Linux is built without CONFIG_RSEQ")].findSome? id

def supportsInheritedTarget (target : OpenTarget) : Bool :=
  match target.testDriverFile with
  | .is file => !file.driver.keepsState
  | .isNot => match target.testSocket with
    | .is _ => false
    | .isNot | .unknown => true
  | .unknown => true

private def hasUnsupportedInheritedTarget (inherited : Inherited) : Bool :=
  inherited.openFiles.openFiles.toList.any fun (_, openFile) =>
    !supportsInheritedTarget openFile.target

private def hasUnheldPipeEnd (inherited : Inherited) : Bool :=
  let held : Std.TreeSet OpenFileId compare := inherited.descriptors.descriptors.foldl
    (fun held _ entry => held.insert entry.openFileId) {}
  inherited.openFiles.openFiles.toList.any fun (id, openFile) =>
    openFile.target matches .pipe _ &&
      !openFile.hasFlag Syscalls.Files.OpenFlags.O_PATH && !held.contains id

def externalPipeFailure (inherited : Inherited) : Option Failure :=
  if !inherited.pipes.toList.any (·.2.externalReaders != 0) then none
  else
    let external (id : PipeId) : Bool :=
      (inherited.pipes.get? id).any (·.externalReaders != 0)
    let nonPathCounts := inherited.openFiles.pipeDescriptionCounts
    let openFilesList := inherited.openFiles.openFiles.toList
    [failsIf (inherited.pipes.toList.any fun (_, pipe) =>
        pipe.externalReaders != 0 && !pipe.valid)
        (.unsupported "an invalid pipe state with a read end held outside the model"),
      failsIf (inherited.pipes.toList.any fun (id, pipe) =>
        pipe.externalReaders != 0 &&
          Pipe.openDescriptionLimit ≤ pipe.externalReaders + nonPathCounts.getD id 0)
        (.unsupported "a pipe whose open-description count reaches Linux's 32-bit unsigned limit"),
      failsIf (openFilesList.any fun (_, openFile) => match openFile.target.testPipe with
        | .is id => external id && decide openFile.Readable
        | .isNot | .unknown => false)
        (.unsupported "an inherited read end of a pipe with a read end held outside the model"),
      failsIf (openFilesList.any fun (_, openFile) => match openFile.target.testPipe with
        | .is id => external id && openFile.hasFlag Syscalls.Files.OpenFlags.O_DIRECT
        | .isNot | .unknown => false)
        (.unsupported "a packet-mode (O_DIRECT) end of a pipe with a read end held outside the model")].findSome? id

private def sharesFilePage (inherited : Inherited) : Bool :=
  let pages := inherited.fileSystem.pages
  (pages.foldl (·.insert ·) (∅ : Std.TreeSet BackingStore.PageId compare)).size != pages.length

def inheritedFailure (inherited : Inherited) : Option Failure :=
  [failsIf (hasUnsupportedInheritedTarget inherited)
      (.unsupported "an inherited socket or driver file whose state the loader does not build"),
    failsIf (!inherited.fileSystem.pages.all inherited.backing.allocated)
      (.unsupported "an inherited file page that the image's pages would share"),
    failsIf (sharesFilePage inherited) (.unsupported "a page backs two positions of inherited files"),
    failsIf (hasUnheldPipeEnd inherited)
      (.unsupported "a pipe end that no inherited descriptor holds"),
    externalPipeFailure inherited,
    failsIf ((inherited.limits.limit RLIMIT_CPU).toOption.any (·.soft != RLIM_INFINITY))
      (.unsupported cpuLimitGap),
    failsIf (!inherited.ttys.toList.all (·.2.valid))
      (.unsupported "an inherited tty with a cursor past its queue or modes no tty has"),
    failsIf inherited.mdwe (.unsupported "the caller's memory-deny-write-execute is inherited"),
    failsIf inherited.tscDisabled (.unsupported "the caller made RDTSC fault (PR_SET_TSC)"),
    failsIf inherited.ioPorts (.unsupported "the caller has I/O port access"),
    failsIf (!inherited.fileIdentitiesMapped)
      (.unsupported "an identity file calls use is unmapped in a user namespace"),
    failsIf (inherited.parentTgid.any (·.toNat ≥ pidMaxLimit))
      (.unsupported "a parent ID at or above Linux's PID_MAX_LIMIT (2^22)")].findSome? id

def spanPages (executable : Executable) : Nat := pageAlign executable.mappingSize / pageSize

def LoadSegment.filePages (segment : LoadSegment) : Nat :=
  (segment.fileRegionEnd - pageStart segment.vaddr) / pageSize

def LoadSegment.bssPages (segment : LoadSegment) : Nat :=
  if segment.filesz < segment.memsz then (segment.bssEnd - segment.fileRegionEnd) / pageSize else 0

def wholeSpanWritable (executable : Executable) : Bool :=
  executable.isPie ∧ executable.loads.head?.any (·.permissions.write)

def imagePages (executable : Executable) (l : Layout) : Nat :=
  (l.top - l.bottom) / pageSize + spanPages executable

def dataPages (executable : Executable) (writableSpan : Bool := false) : Nat :=
  let segments := (executable.loads.map fun segment =>
    (if segment.permissions.write then segment.filePages else 0) + segment.bssPages).sum
  if wholeSpanWritable executable ||
      (writableSpan && executable.loads.head?.any (·.permissions.write)) then
    max segments (spanPages executable)
  else segments

def largestCharge (executable : Executable) (l : Layout) : Nat :=
  ((l.top - l.bottom) / pageSize :: (if wholeSpanWritable executable then [spanPages executable] else []) ++
    executable.loads.flatMap fun segment =>
      [if segment.permissions.write then segment.filePages else 0, segment.bssPages]).foldl max 0

def limitFailure (executable : Executable) (launch : Launch) (l : Layout)
    (interpreter : Option Interpreter) : Option Failure :=
  let interpreterElf := interpreter.map (·.elf)
  let pages := imagePages executable l + (interpreterElf.map spanPages).getD 0
  let data := dataPages executable + (interpreterElf.map (dataPages · true)).getD 0
  let maps := executable.loads.length + (interpreterElf.map (·.loads.length)).getD 0
  let charge := max (largestCharge executable l) (interpreterElf.elim 0 fun elf =>
    max (largestCharge elf l) (if elf.loads.head?.any (·.permissions.write) then spanPages elf else 0))
  [failsIf ((launch.limit? RLIMIT_AS).any (· < pages * pageSize))
      (.unsupported "RLIMIT_AS could refuse the image"),
    failsIf ((launch.limit? RLIMIT_DATA).any (· < data * pageSize))
      (.unsupported "RLIMIT_DATA could refuse the image"),
    failsIf (launch.host.maxMapCount < 3 * maps + 1)
      (.unsupported "vm.max_map_count could refuse the image"),
    failsIf (launch.host.overcommit = 0 ∧ launch.host.memory.all (· < charge))
      (.unsupported "vm.overcommit_memory 0 could refuse a charge larger than RAM plus swap")].findSome? id

def Executable.spanMapOverflows (executable : Executable) : Bool :=
  executable.loads.head?.any fun first =>
    first.filesz ≠ 0 ∧ Syscalls.Memory.Range.fileMapOverflows Syscalls.Files.maxFileOffset
      (first.offset - first.vaddr % pageSize) (pageAlign executable.mappingSize)

def argumentCopyMayFail (launch : Launch) (bytes : Nat) : Bool :=
  let pages := pageAlign (bytes + 8) / pageSize + 1
  (launch.limit? RLIMIT_AS).any (· < pages * pageSize) ||
    (launch.host.overcommit = 0 && launch.host.memory.all (· < pages))

def Executable.headerFailure (executable : Executable) : Option Failure :=
  [failsIf (!(executable.type = ET_EXEC ∨ executable.type = ET_DYN))
      (.refused Syscalls.Errno.ENOEXEC.val "not an executable"),
    failsIf (executable.machine ≠ EM_X86_64) (.refused Syscalls.Errno.ENOEXEC.val "not an x86-64 executable"),
    failsIf (!validProgramHeaderCount executable.phnum)
      (.refused Syscalls.Errno.ENOEXEC.val "invalid program headers (load_elf_phdrs)")].findSome? id

def Layout.launchFailure (l : Layout) (executable : Executable) (input : Input) (launch : Launch) :
    Option Failure :=
  let strings := input.execfn :: input.envp ++ l.arguments
  [failsIf (input.execfn.isEmpty ∨ Syscalls.Files.pathMax ≤ input.execfn.length)
      (.unsupported "an empty path, or one of PATH_MAX bytes or more"),
    hostFailure launch.host,
    inheritedFailure launch.inherited,
    failsIf (!launch.credentials.capabilities.subset launch.credentials.permittedCapabilities)
      (.unsupported "effective capabilities exceed permitted capabilities"),
    failsIf (!launch.credentials.ambientCapabilities.subset launch.credentials.permittedCapabilities ||
      !launch.credentials.ambientCapabilities.subset launch.credentials.inheritableCapabilities)
      (.unsupported "ambient capabilities exceed permitted or inheritable capabilities"),
    failsIf launch.stackLimit?.isNone (.unsupported "the launch does not give RLIMIT_STACK"),
    failsIf (!launch.inherited.limits.isComplete)
      (.unsupported "the launch does not give every resource limit"),
    limitFailure executable launch l none,
    failsIf (strings.any (·.contains 0)) (.unsupported "a string holds a zero byte"),
    failsIf (strings.any (·.length + 1 > maxArgStrlen))
      (.refused Syscalls.Errno.E2BIG.val "a string exceeds MAX_ARG_STRLEN (valid_arg_len)"),
    failsIf (l.limit ≤ l.pointers ∨ l.limit - l.pointers < l.top - 8 - l.low)
      (.refused Syscalls.Errno.E2BIG.val "the strings exceed the argument limit (bprm_stack_limits)"),
    failsIf (max launch.stackLimit pageSize < l.top - pageStart l.low)
      (.refused Syscalls.Errno.E2BIG.val "the strings exceed RLIMIT_STACK (get_arg_page)"),
    executable.headerFailure].findSome? id

private def executeOnlyWithPku (executable : Executable) (launch : Launch) : Bool :=
  launch.host.pku && executable.loads.any (·.flags &&& (PF_R ||| PF_W ||| PF_X) == PF_X)

def Layout.overlapsStack (l : Layout) (launch : Launch) (start finish : Nat) : Bool :=
  start < finish ∧ start < l.top ∧ l.bottom < finish + launch.stackGuardGap

def Executable.occupies (executable : Executable) (bias start finish : Nat) : Bool :=
  executable.loads.any fun segment =>
    let (low, high) := (segment.shift bias).installedPages
    low < high && low < finish && start < high

def lowestUnfixedMapping (launch : Launch) : Nat := max pageSize launch.dacMmapMinAddr

def Executable.freeRangeFits (executable : Executable) (launch : Launch) (mainBias span : Nat)
    (overlapsStack : Nat → Nat → Bool) : Bool :=
  let low := lowestUnfixedMapping launch
  let ends := executable.loads.map fun segment => (segment.shift mainBias).installedPages.2
  (low :: (taskSize - span) :: ends).any fun start =>
    low ≤ start && start + span ≤ taskSize && !overlapsStack start (start + span) &&
      !executable.occupies mainBias start (start + span)

def hugeInterpreterSpan (span : Nat) : Bool := taskSize / 2 < span

def Layout.interpreterBiasImpossible (l : Layout) (executable : Executable) (launch : Launch)
    (choice : Choice) (interpreter : Interpreter) : Bool :=
  let elf := interpreter.elf
  let offset := choice.interpreterBias.getD 0
  match elf.loads.head? with
  | none => false
  | some first =>
    if elf.type == ET_EXEC then offset != 0
    else if elf.type != ET_DYN || elf.mappingSize == 0 || first.filesz == 0 ||
        pageStart first.vaddr != elf.mappingStart || hugeInterpreterSpan (pageAlign elf.mappingSize) ||
        !executable.freeRangeFits launch (bias executable choice) (pageAlign elf.mappingSize)
          (l.overlapsStack launch) then false
    else
      let start := add64 (pageStart first.vaddr) offset
      let finish := start + pageAlign elf.mappingSize
      wordModulus ≤ offset || taskSize < finish || l.overlapsStack launch start finish ||
        executable.occupies (bias executable choice) start finish || start < lowestUnfixedMapping launch

def interpreterMappingFailure (executable : Executable) (launch : Launch) (mainBias offset : Nat)
    (overlapsStack : Nat → Nat → Bool) (interpreter : Interpreter) : Option Failure := do
  let interpreterElf := interpreter.elf
  if interpreterElf.type != ET_EXEC && interpreterElf.type != ET_DYN then
    return .killed "unsupported interpreter ELF type (load_elf_interp)"
  if interpreterElf.mappingSize == 0 then return .killed "the interpreter maps nothing (total_mapping_size)"
  let some first := interpreterElf.loads.head? | none
  let start := add64 (pageStart first.vaddr) offset
  let finish := start + pageAlign interpreterElf.mappingSize
  let span := pageAlign interpreterElf.mappingSize
  [failsIf (first.filesz = 0 || pageStart first.vaddr != interpreterElf.mappingStart)
      (.unsupported "interpreter first PT_LOAD does not establish the modeled mapping span"),
    failsIf (interpreterElf.isPie && !executable.freeRangeFits launch mainBias span overlapsStack)
      (.killed "no free range fits the interpreter (vm_mmap)"),
    failsIf (interpreterElf.isPie && hugeInterpreterSpan span)
      (.unsupported "an interpreter span Linux's mmap search may fail to place"),
    failsIf ((interpreterElf.type = ET_EXEC && offset != 0) || wordModulus ≤ offset)
      (.unsupported "invalid interpreter bias"),
    failsIf (interpreterElf.isPie && start < lowestUnfixedMapping launch)
      (.unsupported "interpreter placement is below the mmap minimum"),
    failsIf (taskSize < finish)
      (.unsupported "interpreter mapping span exceeds TASK_SIZE"),
    failsIf (overlapsStack start finish || executable.occupies mainBias start finish)
      (.unsupported "interpreter mapping span is not free"),
    failsIf (executeOnlyWithPku interpreterElf launch)
      (.unsupported "an execute-only interpreter segment, with protection keys"),
    interpreterElf.loads.findSome? fun segment =>
      segmentFailure interpreterElf launch 0 (segment.shift offset),
    failsIf interpreterElf.spanMapOverflows
      (.killed "the interpreter's span passes the largest file offset (file_mmap_ok)")].findSome? id

private def Layout.interpreterFailure (l : Layout) (executable : Executable) (launch : Launch)
    (choice : Choice) (interpreter : Interpreter) : Option Failure := do
  let interpreterElf := interpreter.elf
  if interpreterElf.type != ET_EXEC && interpreterElf.type != ET_DYN then
    return .killed "unsupported interpreter ELF type (load_elf_interp)"
  if interpreterElf.mappingSize == 0 then return .killed "the interpreter maps nothing (total_mapping_size)"
  let some _ := interpreterElf.loads.head? | none
  let some offset := choice.interpreterBias | some (.unsupported "missing interpreter bias")
  interpreterMappingFailure executable launch (bias executable choice) offset (l.overlapsStack launch)
    interpreter

private def Layout.mainPieFailure (l : Layout) (executable : Executable) (launch : Launch)
    (choice : Choice) : Option Failure := do
  let some first := executable.loads.head? | none
  let address := add64 choice.loadBias (pageStart first.vaddr)
  let finish := address + pageAlign executable.mappingSize
  [failsIf (first.filesz = 0 || pageStart first.vaddr != executable.mappingStart)
      (.unsupported "main PIE first PT_LOAD does not establish the modeled mapping span"),
    failsIf (taskSize < finish || (address < l.top && l.bottom < finish))
      (.killed "the main PIE's first mapping passes TASK_SIZE or meets the stack (vm_mmap)"),
    failsIf (l.overlapsStack launch address finish)
      (.unsupported "main PIE mapping span in the stack's guard gap")].findSome? id

def Layout.imageFailure (l : Layout) (executable : Executable) (launch : Launch)
    (choice : Choice) (interpreter : Option Interpreter) : Option Failure :=
  let pie := executable.isPie
  let staticPie := executable.isStaticPie
  [failsIf (staticPie ∧ executable.loads.head?.any (·.vaddr ≠ 0))
      (.unsupported "a static PIE whose first segment is not at address 0"),
    failsIf (staticPie ∧ taskSize < executable.mappingSize)
      (.unsupported "a static PIE larger than the address space"),
    failsIf (executeOnlyWithPku executable launch)
      (.unsupported "an execute-only segment, with protection keys"),
    if executable.interpreterHeader.isSome != interpreter.isSome then
      some (.unsupported "missing opened ELF interpreter")
    else failsIf (interpreter.isSome && !(choice.Possible executable))
      (.unsupported "invalid interpreter bias choice"),
    failsIf executable.loads.isEmpty (.unsupported "a program without loadable segments"),
    failsIf (pie ∧ executable.mappingSize = 0)
      (.killed "a PIE maps nothing (total_mapping_size)"),
    if pie && interpreter.isSome then l.mainPieFailure executable launch choice else none,
    if interpreter.isSome then limitFailure executable launch l interpreter else none,
    executable.loads.findSome? (segmentFailure executable launch (bias executable choice)),
    failsIf (pie ∧ executable.spanMapOverflows)
      (.killed "a PIE's span passes the largest file offset (file_mmap_ok)"),
    interpreter.bind (l.interpreterFailure executable launch choice),
    failsIf (taskSize ≤ entryPoint executable choice interpreter)
      (.killed "the entry point is not below TASK_SIZE (load_elf_binary)"),
    failsIf (max launch.execStackLimit (l.top - l.extent) < l.top - l.bottom)
      (.killed "the stack exceeds RLIMIT_STACK (create_elf_tables)"),
    failsIf (executable.loads.any fun segment =>
        let (start, finish) := (segment.shift (bias executable choice)).pages
        l.overlapsStack launch start finish)
      (.unsupported "a segment overlaps the stack or its guard gap")].findSome? id

def Layout.failure (l : Layout) (executable : Executable) (input : Input) (launch : Launch)
    (choice : Choice) (interpreter : Option Interpreter) : Option Failure :=
  match l.launchFailure executable input launch with
  | some reason => some reason
  | none => l.imageFailure executable launch choice interpreter

def failure (executable : Executable) (input : Input) (launch : Launch) (choice : Choice)
    (interpreter : Option Interpreter) : Option Failure :=
  (layout executable input launch choice).failure executable input launch choice interpreter

end LinuxUser.Loader
