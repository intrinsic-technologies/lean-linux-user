import LinuxUserPrelude.Entry.Descriptors
import LinuxUserPrelude.Observable.State

namespace LinuxUserPrelude

open LinuxUser

namespace TtyInput

def scanToLineStartEndOfFile :
    Bool → List LinuxUser.Tty.Input → Option (List UInt8 × Nat)
  | _, [] => none
  | true, .endOfFile :: _ => some ([], 1)
  | false, .endOfFile :: rest => do
      let (bytes, consumed) ← scanToLineStartEndOfFile true rest
      return (bytes, consumed + 1)
  | _, .byte byte :: rest => do
      let (bytes, consumed) ← scanToLineStartEndOfFile false rest
      return (byte :: bytes, consumed + 1)
  | _, .lineEnd byte :: rest => do
      let (bytes, consumed) ← scanToLineStartEndOfFile true rest
      return (byte :: bytes, consumed + 1)

def readToLineStartEndOfFile? (tty : Tty) : Option (List UInt8 × Nat) := do
  guard tty.canonical
  scanToLineStartEndOfFile true tty.remainingInput

def consumeToLineStartEndOfFile (tty : Tty) : Tty :=
  match readToLineStartEndOfFile? tty with
  | none => tty
  | some (_, consumed) => { tty with inputCursor := tty.inputCursor + consumed }

end TtyInput

def Endpoint.inputBytes? (state : KernelState) (offset : Nat) : Endpoint → Option (List UInt8)
  | .tty id => do
    let tty ← state.external.tty? id
    let result ← TtyInput.readToLineStartEndOfFile? tty
    pure result.1
  | .file id => do
    let contents ← state.external.fileSystem.contents.get? id
    let size ← contents.size?
    contents.read state.external.backing offset size

def Endpoint.outputReference? (state : KernelState) (openFile : OpenFile) :
    Endpoint → Option Nat
  | .tty _ => some 0
  | .file id =>
    if openFile.hasFlag Syscalls.Files.OpenFlags.O_APPEND then
      (state.external.fileSystem.contents.get? id).bind FileContents.size?
    else some openFile.offset

def Endpoint.pendingOutput? (state : KernelState) (reference : Nat) :
    Endpoint → Option (List UInt8)
  | .tty id => (state.external.tty? id).map Tty.remainingOutput
  | .file id => do
    let contents ← state.external.fileSystem.contents.get? id
    let size ← contents.size?
    contents.read state.external.backing reference size

structure IOPlan where
  input : Endpoint
  output : Endpoint
  inputOpenFile : OpenFileId
  outputOpenFile : OpenFileId
  outputReference : Nat
  credentials : Credentials

def IOPlan.RegularTargetsDistinct (plan : IOPlan) : Prop :=
  match plan.input, plan.output with
  | .file input, .file output => input ≠ output
  | _, _ => True

structure DescriptorFacts (initial : KernelState) (task : Task) (bytes : List UInt8)
    (readRequest : Nat) (plan : IOPlan) (table : FileTable)
    (stdinEntry stdoutEntry : DescriptorEntry) (stdin stdout : OpenFile) : Prop where
  currentTask : initial.external.currentTask? = some task
  tablePresent : initial.external.fileTable? task.fileTable = some table
  stdinPresent : table.descriptors.get? STDIN_FILENO = some stdinEntry
  stdoutPresent : table.descriptors.get? STDOUT_FILENO = some stdoutEntry
  stdinOpenFile : stdinEntry.openFileId = plan.inputOpenFile
  stdoutOpenFile : stdoutEntry.openFileId = plan.outputOpenFile
  stdinDescription : initial.external.openFiles.openFiles.get? plan.inputOpenFile = some stdin
  stdoutDescription : initial.external.openFiles.openFiles.get? plan.outputOpenFile = some stdout
  stdinTarget : stdin.target = plan.input.toOpenTarget
  stdoutTarget : stdout.target = plan.output.toOpenTarget
  readable : OpenFile.Readable stdin
  writable : OpenFile.Writable stdout
  ttyOutputBlocking : ∀ id, plan.output = .tty id →
    stdout.hasFlag Syscalls.Files.OpenFlags.O_NONBLOCK = false
  inputModeled : Endpoint.Modeled initial plan.input
  outputModeled : Endpoint.Modeled initial plan.output
  inputBytes : Endpoint.inputBytes? initial stdin.offset plan.input = some bytes
  inputLengthSigned : bytes.length < 2 ^ 63
  outputReference :
    Endpoint.outputReference? initial stdout plan.output = some plan.outputReference
  outputEmpty : Endpoint.pendingOutput? initial plan.outputReference plan.output = some []
  credentials : plan.credentials = task.credentials
  regularTargetsDistinct : plan.RegularTargetsDistinct
  fileOutputLimit : ∀ file, plan.output = .file file →
    ∃ process limit,
      initial.external.process? task.process = some process ∧
        (process.limits.limit RLIMIT_FSIZE).toOption = some limit ∧
      (limit.soft = -1 ∨ plan.outputReference + bytes.length ≤ limit.soft.toNat)
  fileInputRange : ∀ file, plan.input = .file file →
    stdin.offset + bytes.length + readRequest ≤ Syscalls.Files.maxFileOffset
  fileOutputInitialRange : ∀ file, plan.output = .file file →
    Syscalls.Files.TransferRangeValid stdout.offset bytes.length
  fileOutputRange : ∀ file, plan.output = .file file →
    plan.outputReference + bytes.length ≤ Syscalls.Files.writeMaximum stdout
      (((initial.external.fileSystem.metadata.get? file).bind (·.maxBytes.toOption)).map
        fun bounds => .exact bounds.low)
  fileOutputExclusive : ∀ file, plan.output = .file file → FilePagesExclusive initial file
  fileOutputCanonical : ∀ file, plan.output = .file file → FileContentsCanonical initial file
  fileOutputUnsealed : ∀ file metadata, plan.output = .file file →
    initial.external.fileSystem.metadata.get? file = some metadata →
    metadata.seals.holdsAny (FileSeals.F_SEAL_WRITE ||| FileSeals.F_SEAL_FUTURE_WRITE |||
      FileSeals.F_SEAL_GROW) = false
  fileOutputIdentitiesMapped : ∀ file, plan.output = .file file →
    initial.external.hostFacts.fileIdentitiesMapped = .known true

private def modifyAt {α β : Type} [DecidableEq α] (key : α) (f : β → β)
    (values : α → Option β) : α → Option β :=
  fun candidate => if candidate = key then (values candidate).map f else values candidate

private def writeBytes (before : List UInt8) (position : Nat) (bytes : List UInt8) : List UInt8 :=
  before.take position ++ List.replicate (position - before.length) 0 ++ bytes ++
    before.drop (position + bytes.length)

def updateInput (plan : IOPlan) (bytes : List UInt8)
    (observed : ObservableView) : ObservableView :=
  match plan.input with
  | .tty id =>
    let ttys := modifyAt id TtyInput.consumeToLineStartEndOfFile observed.ttys
    { observed with ttys }
  | .file _ =>
    let openFiles := modifyAt plan.inputOpenFile
      (fun openFile => { openFile with offset := openFile.offset + bytes.length })
      observed.openFiles
    { observed with openFiles }

def updateOutput (plan : IOPlan) (bytes : List UInt8)
    (observed : ObservableView) : ObservableView :=
  match plan.output with
  | .tty id =>
    let ttys := modifyAt id (fun tty => tty.writeOutput bytes) observed.ttys
    { observed with ttys }
  | .file id =>
    if bytes.isEmpty then observed else
    let sizes := modifyAt id (fun size => size.map fun size =>
      max size (plan.outputReference + bytes.length)) observed.sizes
    let files := modifyAt id (fun contents => contents.map fun contents =>
      writeBytes contents plan.outputReference bytes) observed.files
    let metadata :=
      modifyAt id (fun metadata => metadata.removePrivileges plan.credentials)
        observed.metadata
    let openFiles := modifyAt plan.outputOpenFile
      (fun openFile => { openFile with offset := plan.outputReference + bytes.length })
      observed.openFiles
    { observed with sizes, files, metadata, openFiles }

def update (plan : IOPlan) (bytes : List UInt8) (observed : ObservableView) : ObservableView :=
  updateOutput plan bytes (updateInput plan bytes observed)

def externalOutput? (plan : IOPlan) (observed : ObservableView) : Option (List UInt8) :=
  match plan.output with
  | .tty id => (observed.ttys id).map Tty.remainingOutput
  | .file id =>
    ((observed.files id).bind fun bytes => bytes).map
      fun bytes => bytes.drop plan.outputReference

def OutputValid (plan : IOPlan) (observed : ObservableView) : Prop :=
  match plan.output with
  | .tty id => ∀ tty, observed.ttys id = some tty → tty.valid = true
  | .file _ => True

def DescriptorPrecondition (initial : KernelState) (task : Task) (bytes : List UInt8)
    (readRequest : Nat) (plan : IOPlan) : Prop :=
  (∃ table stdinEntry stdoutEntry stdin stdout,
    DescriptorFacts initial task bytes readRequest plan table stdinEntry stdoutEntry stdin stdout) ∧
  OutputValid plan (view task.fileTable initial) ∧
  externalOutput? plan (view task.fileTable initial) = some []

end LinuxUserPrelude
