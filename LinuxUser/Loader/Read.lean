import Elf.Read
import Elf.Gnu
import LinuxUser.Loader.Failure
import LinuxUser.FileSystem.Resolve
import LinuxUser.Syscalls.Files.Descriptor

namespace LinuxUser.Loader

open Elf

variable {α : Type} [ByteSource α]

def readExecutable (file : α) : Except Elf.Error Executable := do
  let view ← segments file
  let header := view.fileHeader
  let stacks := view.headers.filter (·.type == Elf.PT_GNU_STACK)
  return {
    size := ByteSource.size file
    byte := fun offset => (Elf.byte? file offset).getD 0
    type := header.type
    machine := header.machine
    entry := header.entry
    phoff := header.phoff
    phnum := header.phnum
    loads := view.loads.map fun load =>
      { flags := load.flags, offset := load.offset, vaddr := load.vaddr, filesz := load.filesz
        memsz := load.memsz, align := load.align }
    interpreterHeader := (view.headers.find? (·.type == Elf.PT_INTERP)).map fun header =>
      { offset := header.offset, size := header.filesz }
    executableStack := stacks.getLast?.any (·.flags &&& PF_X != 0) }

private structure RegularFile where
  size : Nat
  byte : Nat → UInt8

private def RegularFile.readLE (file : RegularFile) : Nat → Nat → Nat
  | _, 0 => 0
  | offset, width + 1 => (file.byte offset).toNat + 256 * file.readLE (offset + 1) width

private instance : ByteSource RegularFile := ⟨RegularFile.size, RegularFile.readLE⟩

private def regularFile (contents : FileContents) (backing : BackingStore) :
    Except Failure RegularFile := do
  let .known size pages := contents | throw (.unsupported "unknown executable file contents")
  let bytes : BackingStore := {
    nextPage := BackingStore.pageCount size
    pages := pages.filterMap fun _ page => backing.pages.get? page }
  return ⟨size, bytes.read 0⟩

private def RegularFile.mappedByte (file : RegularFile) (offset : Nat) : UInt8 :=
  if offset < pageAlign file.size then file.byte offset else 0

def readExecutableFile (contents : FileContents) (backing : BackingStore) :
    Except Failure Executable := do
  let file ← regularFile contents backing
  let size := file.size
  if size ≥ 2 && file.byte 0 == '#'.toNat.toUInt8 && file.byte 1 == '!'.toNat.toUInt8 then
    throw (.unsupported "execve of a script")
  match readExecutable file with
  | .ok executable => return { executable with mappedByte := file.mappedByte }
  | .error .notElf64LittleEndian => throw (.unsupported "execve of an ELF outside x86-64-v1")
  | .error .truncatedFileHeader =>
    if size ≥ 4 && file.readLE 0 4 == ELFMAG then
      throw (.unsupported "execve of a truncated ELF header")
    throw (.refused Syscalls.Errno.ENOEXEC.val "not an executable")
  | .error _ => throw (.refused Syscalls.Errno.ENOEXEC.val "invalid ELF program headers")

open Syscalls in
def Executable.interpreterPath (executable : Executable) : Except Failure (Option (List UInt8)) := do
  let some path := executable.interpreterHeader | return none
  unless 2 ≤ path.size && path.size ≤ Files.pathMax do
    throw (.refused Syscalls.Errno.ENOEXEC.val "invalid PT_INTERP size")
  unless path.offset + path.size ≤ Files.maxFileOffset do
    throw (.refused Errno.EINVAL.val "PT_INTERP file range outside the signed file-offset bounds")
  unless path.offset + path.size ≤ executable.size do
    throw (.refused Errno.EIO.val "short read of PT_INTERP")
  unless executable.byte (path.offset + path.size - 1) == 0 do
    throw (.refused Syscalls.Errno.ENOEXEC.val "PT_INTERP does not end in NUL")
  return some (((List.range (path.size - 1)).map fun index =>
    executable.byte (path.offset + index)).takeWhile (· != 0))

def emptyPathExecFailure : Failure :=
  .refused Syscalls.Errno.EACCES.val "exec of the working directory (empty interpreter path)"

open Syscalls in
def checkExecAccess (files : FileSystem) (credentials : Credentials) (file : FileId)
    (metadata : FileMetadata) : Except Failure FileSystemImplementation := do
  if metadata.kind != .regular || files.isDeviceNode file || metadata.noExecMount then
    throw (.refused Errno.EACCES.val "exec requires a regular file on an executable mount")
  match checkPermission metadata credentials { execute := true } with
  | .denied => throw (.refused Errno.EACCES.val "execute permission denied")
  | .unmodeledAcl => throw (.unsupported "execve permission depends on an ACL")
  | .permitted => pure ()
  match Files.checkedOpenImplementation metadata with
  | .error reason => throw (.unsupported reason)
  | .ok implementation => pure implementation

open Syscalls in
def readInterpreterFile (file : FileId) (files : FileSystem) (backing : BackingStore) :
    Except Failure Interpreter := do
  let some contents := files.contents.get? file | throw (.unsupported "unknown interpreter file")
  let bytes ← regularFile contents backing
  unless fileHeaderSize ≤ bytes.size do
    throw (.refused Errno.EIO.val "short read of the interpreter ELF header")
  unless readField bytes 0 EI_MAG == ELFMAG && readField bytes 0 e_machine == EM_X86_64 do
    throw (.refused Errno.ELIBBAD.val "interpreter is not an x86-64 ELF")
  let count := readField bytes 0 e_phnum
  unless validProgramHeaderCount count do
    throw (.refused Errno.ELIBBAD.val "invalid interpreter program header count")
  match readExecutable bytes with
  | .ok executable => return { file, elf := { executable with mappedByte := bytes.mappedByte } }
  | .error .notElf64LittleEndian => throw (.unsupported "interpreter has a non-ELF64 LE identifier")
  | .error _ => throw (.refused Errno.ELIBBAD.val "invalid interpreter program headers")

def mainTailFailure (executable : Executable) (input : Input) (launch : Launch) : Option Failure :=
  let inherited := launch.inherited
  match inherited.fileSystem.resolve inherited.fsContext
      (inherited.callerCredentials.getD launch.credentials) input.execfn .follow with
  | .found file _ =>
    match (inherited.fileSystem.contents.get? file).map (regularFile · inherited.backing) with
    | some (.ok bytes) =>
      failsIf (bytes.size == executable.size && (List.range (pageAlign bytes.size - bytes.size)).any
          fun index => bytes.mappedByte (bytes.size + index) != executable.mappedByte (bytes.size + index))
        (.unsupported "the captured page cache past the main executable's end differs from its mapping")
    | _ => none
  | _ => none

open Syscalls in
def openLaunchInterpreter (executable : Executable) (launch : Launch) :
    Except Failure (Option Interpreter) := do
  let some path ← executable.interpreterPath | return none
  let inherited := launch.inherited
  let credentials := inherited.callerCredentials.getD launch.credentials
  let files := inherited.fileSystem
  unless inherited.fileIdentitiesMapped do
    throw (.unsupported "interpreter filesystem identities are unmapped")
  if path.isEmpty then throw emptyPathExecFailure
  match files.resolve inherited.fsContext credentials path .follow with
  | .found file metadata =>
    let _ ← checkExecAccess files credentials file metadata
    let writers := inherited.openFiles.openFiles.toList.filter (·.2.writable?.isSome)
    if writers.any (fun (_, openFile) =>
        match openFile.target.testFile with
        | .is id => id == file
        | .isNot | .unknown => false) then
      throw (.refused Errno.ETXTBSY.val "interpreter is open for writing")
    if writers.any (fun (_, openFile) => openFile.target.testFile matches .unknown) then
      throw (.unsupported "interpreter open while a writable description outside the model is open")
    return some (← readInterpreterFile file files inherited.backing)
  | .absent _ _ => throw (.refused Errno.ENOENT.val "interpreter path is absent")
  | .error error => throw (.refused error.toErrno.val "interpreter path lookup failed")
  | .gap _ => throw (.unsupported "interpreter path lookup is outside the captured filesystem")

end LinuxUser.Loader
