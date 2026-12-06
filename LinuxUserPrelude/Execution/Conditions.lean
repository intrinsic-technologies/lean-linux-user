import LinuxUserPrelude.Execution.Runs
import LinuxUser.Machine.Profile
import LinuxUser.Engine

namespace LinuxUserPrelude

open LinuxUser

def NotStalling (decisions : Nat → Decision) : Prop :=
  ∀ work, ∃ count, work ≤ userStepCount (decisionsBefore decisions count)

def NeverRejected (initial : KernelState) (decisions : Nat → Decision) : Prop :=
  ∀ n, run Machine.Profile.platform initial decisions n ≠ .reject

def NoDeadend (initial : KernelState) : Prop :=
  ∀ decisions n final events,
    run Machine.Profile.platform initial decisions n = .next final events →
    final.external.tasks.isEmpty = false →
      ∃ schedules mid events', (∀ schedule ∈ schedules, IsSchedule schedule) ∧
        Engine.trace Machine.Profile.platform final schedules = .next mid events' ∧
        (mid.external.tasks.isEmpty = true ∨
          ∃ decision next events'', IsUserStep decision ∧
            Engine.step Machine.Profile.platform mid decision = .next next events'')

def NoDeadendUnder (initial : KernelState) (allowed : Decision → Prop) : Prop :=
  ∀ history, (∀ decision ∈ history, allowed decision) →
    ∀ final events, Engine.trace Machine.Profile.platform initial history = .next final events →
      final.external.tasks.isEmpty = false →
        ∃ schedules mid events',
          (∀ schedule ∈ schedules, allowed schedule ∧ IsSchedule schedule) ∧
          Engine.trace Machine.Profile.platform final schedules = .next mid events' ∧
          (mid.external.tasks.isEmpty = true ∨
            ∃ decision next events'', allowed decision ∧ IsUserStep decision ∧
              Engine.step Machine.Profile.platform mid decision = .next next events'')

def NoGaps (platform : Machine.Platform) (initial : KernelState) (allowed : Decision → Prop)
    (process : ProcessId) (status : ExitStatus) (post : KernelState → Prop) : Prop :=
  ∀ decisions, (∀ decision ∈ decisions, allowed decision) →
    match Engine.trace platform initial decisions with
    | .reject => True
    | .gap _ => False
    | .brokenInvariant _ => False
    | .next final events =>
      events = [] ∨ (events = [.exit process status] ∧ post final)

def TerminatesWithin (platform : Machine.Platform) (initial : KernelState)
    (allowed : Decision → Prop) (process : ProcessId) (status : ExitStatus)
    (post : KernelState → Prop) (bound : Nat) : Prop :=
  ∀ decisions, (∀ decision ∈ decisions, allowed decision) →
    bound ≤ userStepCount decisions →
    match Engine.trace platform initial decisions with
    | .reject => True
    | .gap _ => False
    | .brokenInvariant _ => False
    | .next final events => events = [.exit process status] ∧ post final

def CorrectWithin (platform : Machine.Platform) (initial : KernelState)
    (allowed : Decision → Prop) (process : ProcessId) (status : ExitStatus)
    (post : KernelState → Prop) (bound : Nat) : Prop :=
  NoGaps platform initial allowed process status post ∧
    TerminatesWithin platform initial allowed process status post bound

end LinuxUserPrelude
