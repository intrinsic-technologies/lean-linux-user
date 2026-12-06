import LinuxUser.Loader.Layout
import LinuxUser.FileSystem.Resolve

namespace LinuxUser.Loader

def writeRegion (backing : BackingStore) (first offset : Nat) (bytes : List UInt8) : BackingStore :=
  bytes.zipIdx.foldl (fun backing (value, index) =>
    backing.write (first + (offset + index) / pageSize) ((offset + index) % pageSize) value) backing

structure Image where
  space : AddressSpace := {}
  backing : BackingStore := {}

def mapFresh (s : Image) (start pages : Nat) (permissions : AddressSpace.Permissions)
    (runs : List (Nat × List UInt8)) (kind : AddressSpace.BackingKind := .privateAnonymous)
    (growsDown : Bool := false) : Image :=
  let (first, backing) := s.backing.allocate pages
  { space := s.space.mapPages (start / pageSize) first pages permissions kind growsDown
    backing := runs.foldl (fun backing (offset, bytes) => writeRegion backing first offset bytes)
      (backing.clearPages first pages) }

def mapFile (executable : Executable) (s : Image) (segment : LoadSegment) : Image :=
  let start := pageStart segment.vaddr
  let fileStart := segment.offset - (segment.vaddr - start)
  let kept := if segment.permissions.write ∧ segment.filesz < segment.memsz then
      segment.vaddr + segment.filesz - start
    else segment.fileRegionEnd - start
  let present := min kept (pageAlign executable.size - fileStart)
  if start < segment.fileRegionEnd then
    mapFresh s start ((segment.fileRegionEnd - start) / pageSize) segment.permissions
      [(0, (List.range present).map fun index => executable.mappedByte (fileStart + index))] .elfImage
  else s

def mapBss (s : Image) (segment : LoadSegment) : Image :=
  if segment.filesz < segment.memsz ∧ segment.fileRegionEnd < segment.bssEnd then
    mapFresh s segment.fileRegionEnd ((segment.bssEnd - segment.fileRegionEnd) / pageSize)
      { read := true, write := true, execute := segment.permissions.execute } []
  else s

def mapSegment (executable : Executable) (s : Image) (segment : LoadSegment) : Image :=
  mapBss (mapFile executable s segment) segment

def Executable.imageDataBytes (executable : Executable) : Nat :=
  (executable.loads.foldl (fun stop seg => max stop (seg.vaddr + seg.filesz)) 0) -
    executable.loads.foldl (fun start seg => max start seg.vaddr) 0

def initialProgramBreak (executable : Executable) (choice : Choice) : Nat :=
  let staticPie := executable.isStaticPie
  let brk := if staticPie then pageAlign elfEtDynBase
    else pageAlign (add64 executable.mappingEnd (bias executable choice))
  if choice.randomizeBrk then brk + (if staticPie then 0 else pageSize) + choice.brkOffset
  else brk

def Layout.image (l : Layout) (executable : Executable) (input : Input) (choice : Choice)
    (backing : BackingStore) (file : Option FileId) (interpreter : Option Interpreter) : Image :=
  let s := mapFresh { backing } l.bottom ((l.top - l.bottom) / pageSize)
    { read := true, write := true, execute := executable.executableStack }
    ((([(input.execfn, l.execfn)] ++ input.envp.zip l.envp ++ l.arguments.zip l.argv).map
        fun (string, address) => (address - l.bottom, string ++ [0])) ++
      [(l.platform - l.bottom, platformName ++ [0]), (l.random - l.bottom, choice.random),
        (l.stackPointer - l.bottom, l.table.flatMap word)]) (growsDown := true)
  let offset := bias executable choice
  let s := executable.loads.foldl (fun s segment => mapSegment executable s (segment.shift offset)) s
  let s := interpreter.elim s fun interpreter =>
    interpreter.elf.loads.foldl (fun s segment =>
      mapSegment interpreter.elf s (segment.shift (choice.interpreterBias.getD 0))) s
  let brk := initialProgramBreak executable choice
  { s with space := { s.space with
      programBreak := ⟨brk, brk⟩, executable := file, imageDataBytes := some executable.imageDataBytes
      interpreter := interpreter.map (·.file) } }

private def executableFile (launch : Launch) (path : List UInt8) : Option FileId :=
  match launch.inherited.fileSystem.resolve launch.inherited.fsContext
      (launch.inherited.callerCredentials.getD launch.credentials) path .follow with
  | .found file metadata => if metadata.kind == .regular then some file else none
  | _ => none

def image (executable : Executable) (input : Input) (launch : Launch) (choice : Choice)
    (interpreter : Option Interpreter) (file : Option FileId := executableFile launch input.execfn) :
    Image :=
  (layout executable input launch choice).image executable input choice launch.inherited.backing file interpreter

end LinuxUser.Loader
