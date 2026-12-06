import LinuxUser.KernelState
import LinuxUser.Step
import LinuxUserPrelude.Entry.Descriptors

namespace LinuxUserPrelude

open LinuxUser

def ttyWritten (initial final : KernelState) (id : TtyId) : List UInt8 :=
  let before := ((initial.external.tty? id).map (·.output.length)).getD 0
  (((final.external.tty? id).map (·.output)).getD []).drop before

def FileSystemUnchanged (initial final : KernelState) : Prop :=
  final.external.fileSystem = initial.external.fileSystem ∧
    ∀ page ∈ initial.external.fileSystem.pages, ∀ offset, offset < BackingStore.pageSize →
      final.external.backing.read page offset = initial.external.backing.read page offset

def VisibleStateUnchanged (initial final : KernelState) : Prop :=
  (∀ id, ttyWritten initial final id = []) ∧ FileSystemUnchanged initial final

def Printed (initial : KernelState) (launch : Loader.Launch) (out : List UInt8)
    (final : KernelState) : Prop :=
  (∀ id, ttyWritten initial final id = if outputTty? launch = some id then out else []) ∧
    FileSystemUnchanged initial final

def ExitedWith (initial : KernelState) (tid : Tid) (status : Nat) (events : List Event) : Prop :=
  ∃ task, initial.external.task? tid = some task ∧
    events = [.exit task.process (.exited (status % 256))]

end LinuxUserPrelude
