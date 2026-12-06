import LinuxUser.Syscalls.Files.Descriptor
import LinuxUser.Syscalls.Files.FileOperations
import LinuxUser.Syscalls.Files.Effects
import LinuxUser.Syscalls.Files.Transfer

namespace LinuxUser.Syscalls.Files.Lseek

variable {table : FileTable}

def number : BitVec 64 := 8

structure Arguments where
  descriptor : BitVec 32
  offset : BitVec 64
  whence : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32
  offset := raw.arg2
  whence := raw.arg3.setWidth 32

namespace Arguments

def SEEK_SET : BitVec 32 := 0
def SEEK_CUR : BitVec 32 := 1
def SEEK_END : BitVec 32 := 2
def SEEK_DATA : BitVec 32 := 3
def SEEK_HOLE : BitVec 32 := 4

end Arguments

structure SearchContext (kernel : KernelData) (table : FileTable)
    extends FileContext kernel table where
  size : Nat
  pages : Std.TreeMap Nat BackingStore.PageId compare
  regular : toFileContext.metadata.kind = .regular
  contentsPresent :
    kernel.fileSystem.contents.get? toFileContext.file = some (.known size pages)
  position : Nat

def SearchContext.zeroRange {kernel : KernelData} (context : SearchContext kernel table)
    (first last : Nat) : Bool :=
  match (FileContents.known context.size context.pages).read
      kernel.backing first (last - first) with
  | none => false
  | some bytes => bytes.length == last - first && bytes.all fun byte ↦ byte == 0

def SearchContext.dataResultAllowed {kernel : KernelData} (context : SearchContext kernel table)
    (result : Nat) : Bool :=
  context.position ≤ result && result < context.size && context.zeroRange context.position result

def SearchContext.noDataAllowed {kernel : KernelData} (context : SearchContext kernel table) :
    Bool :=
  context.position < context.size && context.zeroRange context.position context.size

def SearchContext.holeResultAllowed {kernel : KernelData} (context : SearchContext kernel table)
    (result : Nat) : Bool :=
  context.position ≤ result && result ≤ context.size &&
    (result == context.size || context.zeroRange result (result + 1))

abbrev DataResultAllowed {kernel : KernelData} (context : SearchContext kernel table)
    (result : Nat) : Prop :=
  context.dataResultAllowed result = true

abbrev NoDataAllowed {kernel : KernelData} (context : SearchContext kernel table) : Prop :=
  context.noDataAllowed = true

abbrev HoleResultAllowed {kernel : KernelData} (context : SearchContext kernel table)
    (result : Nat) : Prop :=
  context.holeResultAllowed result = true

inductive SearchWhence where
  | data
  | hole

structure DataResult {kernel : KernelData} (context : SearchContext kernel table) where
  offset : Nat
  allowed : DataResultAllowed context offset

structure NoData {kernel : KernelData} (context : SearchContext kernel table) where
  allowed : NoDataAllowed context

structure HoleResult {kernel : KernelData} (context : SearchContext kernel table) where
  offset : Nat
  allowed : HoleResultAllowed context offset

inductive SearchStorageError where
  | io
  | corruption
  | badChecksum

namespace SearchStorageError

def toErrno : SearchStorageError → Errno
  | .io => .EIO
  | .corruption => .EUCLEAN
  | .badChecksum => .EBADMSG

def ofErrno? (error : Errno) : Option SearchStorageError :=
  if error == Errno.EIO then some .io
  else if error == Errno.EUCLEAN then some .corruption
  else if error == Errno.EBADMSG then some .badChecksum
  else none

end SearchStorageError

inductive Choice (kernel : KernelData) (context : SearchContext kernel table) :
    SearchWhence → Type where
  | dataFound (result : DataResult context) : Choice kernel context .data
  | noData (result : NoData context) : Choice kernel context .data
  | holeFound (result : HoleResult context) : Choice kernel context .hole
  | outOfMemory (whence : SearchWhence) : Choice kernel context whence
  | pastInlineData (whence : SearchWhence) : Choice kernel context whence
  | storage (error : SearchStorageError) (whence : SearchWhence) : Choice kernel context whence

namespace Choice

def toAnswers {kernel : KernelData} {context : SearchContext kernel table} {whence : SearchWhence}
    (choice : Choice kernel context whence) : List Answer :=
  match choice with
  | .dataFound result => [.value result.offset]
  | .noData _ => [.error Errno.ENXIO]
  | .holeFound result => [.value result.offset]
  | .outOfMemory _ => [.error Errno.ENOMEM]
  | .pastInlineData _ => [.error Errno.ENOENT]
  | .storage error _ => [.error error.toErrno]

private def readData (kernel : KernelData) (context : SearchContext kernel table) :
    SysM (Choice kernel context .data) := do
  match ← readAnswer with
  | .value result =>
    if allowed : DataResultAllowed context result then return .dataFound ⟨result, allowed⟩
    else throw (.input .invalid)
  | .error error =>
    if error = Errno.ENXIO then
      if allowed : NoDataAllowed context then return .noData ⟨allowed⟩
      else throw (.input .invalid)
    else if error = Errno.ENOMEM then return .outOfMemory .data
    else if error = Errno.ENOENT then return .pastInlineData .data
    else
      let some failure := SearchStorageError.ofErrno? error | throw (.input .invalid)
      return .storage failure .data
  | _ => throw (.input .invalid)

private def readHole (kernel : KernelData) (context : SearchContext kernel table) :
    SysM (Choice kernel context .hole) := do
  match ← readAnswer with
  | .value result =>
    if allowed : HoleResultAllowed context result then return .holeFound ⟨result, allowed⟩
    else throw (.input .invalid)
  | .error error =>
    if error = Errno.ENOMEM then return .outOfMemory .hole
    else if error = Errno.ENOENT then return .pastInlineData .hole
    else
      let some failure := SearchStorageError.ofErrno? error | throw (.input .invalid)
      return .storage failure .hole
  | _ => throw (.input .invalid)

def read (kernel : KernelData) (context : SearchContext kernel table) :
    (whence : SearchWhence) → SysM (Choice kernel context whence)
  | .data => readData kernel context
  | .hole => readHole kernel context

end Choice

private def seekResult (kernel : KernelData) (descriptor : DescriptorContext kernel table)
    (offset : Nat) : Effect :=
  .returning (BitVec.ofNat 64 offset)
    (kernel.setOpenFileOffset descriptor.entry.openFileId descriptor.openFile offset)

def effect (kernel : KernelData) (context : SearchContext kernel table) {whence : SearchWhence}
    (choice : Choice kernel context whence) : Effect :=
  match choice with
  | .dataFound result => seekResult kernel context.toFileContext.toDescriptorContext result.offset
  | .noData _ => .returning Errno.ENXIO.result kernel
  | .holeFound result => seekResult kernel context.toFileContext.toDescriptorContext result.offset
  | .outOfMemory _ => .returning Errno.ENOMEM.result kernel
  | .pastInlineData _ => .returning Errno.ENOENT.result kernel
  | .storage error _ => .returning error.toErrno.result kernel

def checkedOffset (maximum base : Nat) (displacement : Int) : Option Nat :=
  let result := Int.ofNat base + displacement
  if result < 0 || Int.ofNat maximum < result then none else some result.toNat

private def seekBasic (kernel : KernelData) (descriptor : DescriptorContext kernel table)
    (bounds : MaxBytesBounds) (base : Nat) (displacement : Int) : SysM (BitVec 64) :=
  match checkedOffset bounds.high base displacement with
  | none => applyEffect (.returning Errno.EINVAL.result kernel)
  | some offset =>
    if bounds.low < offset then
      throw (.gap "the lseek offset is between the file's block-mapped and extent-mapped limits")
    else applyEffect (seekResult kernel descriptor offset)

private def executeSearch (kernel : KernelData) (file : FileContext kernel table)
    (arguments : Arguments) (whence : SearchWhence) : SysM (BitVec 64) := do
  if arguments.offset.toInt < 0 then return Errno.ENXIO.result
  let position := arguments.offset.toInt.toNat
  match regular : file.metadata.kind with
  | .regular =>
    match contentsPresent : kernel.fileSystem.contents.get? file.file with
    | some (.known size pages) =>
      if size ≤ position then return Errno.ENXIO.result
      let context : SearchContext kernel table := {
        file with size, pages, regular, contentsPresent, position }
      let choice ← Choice.read kernel context whence
      applyEffect (effect kernel context choice)
    | some (.unknown (some size)) =>
      if size ≤ position then return Errno.ENXIO.result
      throw (.gap "lseek regular-file contents are unknown")
    | some (.unknown none) | none => throw (.gap "lseek regular-file size is unknown")
  | .directory => throw (.gap "directory lseek is outside the model")
  | .symbolicLink _ => throw (.gap "symbolic-link lseek is outside the model")
  | .device _ => deviceNodeGap "lseek"

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  let some descriptor ← descriptorContext? kernel table arguments.descriptor.toNat
    | return Errno.EBADF.result
  if descriptor.openFile.hasFlag OpenFlags.O_PATH then return Errno.EBADF.result
  if arguments.whence.toNat > Arguments.SEEK_HOLE.toNat then return Errno.EINVAL.result
  match FileOperations.llseekRoute descriptor with
  | .method llseek => applyEffect (seekResult kernel descriptor (← llseek))
  | .error error => return error.result
  | .gap reason => throw (.gap reason)
  | .file =>
    let some file := fileContext? kernel descriptor | throw (.gap "lseek file metadata is unknown")
    gapOnDeviceNodeOrDevtmpfsFile "lseek" file.metadata
    match file.metadata.kind with
    | .directory => throw (.gap "directory lseek is outside the model")
    | .symbolicLink _ => throw (.gap "symbolic-link lseek is outside the model")
    | .device _ => deviceNodeGap "lseek"
    | .regular =>
      if arguments.whence == Arguments.SEEK_DATA then executeSearch kernel file arguments .data
      else if arguments.whence == Arguments.SEEK_HOLE then
        executeSearch kernel file arguments .hole
      else if arguments.whence == Arguments.SEEK_CUR && arguments.offset == 0 then
        applyEffect (.returning (BitVec.ofNat 64 descriptor.openFile.offset) kernel)
      else
        let bounds ← file.metadata.maxBytes.require .lseekMaxBytes
        if arguments.whence == Arguments.SEEK_SET then
          seekBasic kernel descriptor bounds 0 arguments.offset.toInt
        else if arguments.whence == Arguments.SEEK_CUR then
          seekBasic kernel descriptor bounds descriptor.openFile.offset arguments.offset.toInt
        else
          match (kernel.fileSystem.contents.get? file.file).bind FileContents.size? with
          | some size => seekBasic kernel descriptor bounds size arguments.offset.toInt
          | none => throw (.gap "lseek regular-file size is unknown")

end LinuxUser.Syscalls.Files.Lseek
