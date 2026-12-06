import LinuxUser.Syscalls.Files.FileSync

namespace LinuxUser.Syscalls.Files.Fdatasync

def number : BitVec 64 := 75

structure Arguments where
  descriptor : BitVec 32

def Arguments.decode (raw : RawArguments) : Arguments where
  descriptor := raw.arg1.setWidth 32

abbrev Choice (metadata : FileMetadata) := FileSync.Choice metadata

namespace Choice

def toAnswers {metadata : FileMetadata} (choice : Choice metadata) : List Answer :=
  FileSync.Choice.toAnswers choice

def read (metadata : FileMetadata) : SysM (Choice metadata) :=
  FileSync.Choice.read metadata

end Choice

def effect {metadata : FileMetadata} (kernel : KernelData) (choice : Choice metadata) : Effect :=
  FileSync.effect kernel choice

def execute (arguments : Arguments) : SysM (BitVec 64) := do
  let kernel := (← get).kernel
  let table ← getFileTable
  match ← FileSync.checkDescriptor "fdatasync" kernel table arguments.descriptor.toNat with
  | .error error => return error.result
  | .ok metadata =>
    let choice ← Choice.read metadata
    applyEffect (effect kernel choice)

end LinuxUser.Syscalls.Files.Fdatasync
