import LinuxUserPrelude.Musl.Entry
import LinuxUserPrelude.Observable.Change

namespace LinuxUserPrelude.Musl

open LinuxUser

def CrashEvents (initial : KernelState) (tid : Tid) (events : List Event) : Prop :=
  ∃ task trap, initial.external.task? tid = some task ∧
    trap.is X86.Helpers.GP_Exception = true ∧
    events = [.trap tid trap, .exit task.process (.killed Signal.SIGSEGV true)]

def CrashedAtStartup (launch : Loader.Launch) (initial final : KernelState) (tid : Tid)
    (events : List Event) : Prop :=
  securityCheckRuns launch ∧ CrashEvents initial tid events ∧ VisibleStateUnchanged initial final

end LinuxUserPrelude.Musl
