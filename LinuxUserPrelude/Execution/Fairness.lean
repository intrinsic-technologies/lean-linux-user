import LinuxUserPrelude.Execution.Runs

namespace LinuxUserPrelude

open LinuxUser

def TakesTaskStep (platform : Machine.Platform) (state : KernelState) (tid : Tid)
    (decision : Decision) : Prop :=
  IsUserStep decision ∧
    (match decision with
     | .resume target _ => target = tid
     | _ => state.external.current = some tid) ∧
    (Engine.step platform state decision matches .next ..)

def TaskCanAdvance (platform : Machine.Platform) (state : KernelState)
    (allowed : Decision → Prop) (tid : Tid) : Prop :=
  (state.external.task? tid).isSome ∧
    ∃ count, (count = 0 ∨ allowed (.schedule tid)) ∧
      match Engine.trace platform state (List.replicate count (.schedule tid)) with
      | .next ready _ => ready.external.task? tid = none ∨
          ∃ decision, allowed decision ∧ TakesTaskStep platform ready tid decision
      | _ => False

def InfinitelyOftenWhileLive (platform : Machine.Platform) (initial : KernelState)
    (decisions : Nat → Decision) (occurs : KernelState → Decision → Prop) : Prop :=
  ∀ start, ∃ index ≥ start,
    match run platform initial decisions index with
    | .next state _ => state.external.tasks.isEmpty = false ∧ occurs state (decisions index)
    | _ => False

def FairRun (platform : Machine.Platform) (initial : KernelState) (allowed : Decision → Prop)
    (decisions : Nat → Decision) : Prop :=
  (∀ index, allowed (decisions index)) ∧
    (∀ count, run platform initial decisions count matches .next ..) ∧
    ∀ tid,
      InfinitelyOftenWhileLive platform initial decisions (fun state _ =>
        TaskCanAdvance platform state allowed tid) →
      InfinitelyOftenWhileLive platform initial decisions (fun state decision =>
        state.external.task? tid = none ∨ TakesTaskStep platform state tid decision)

def TerminatesOnFairRuns (platform : Machine.Platform) (initial : KernelState)
    (allowed : Decision → Prop) (process : ProcessId) (status : ExitStatus)
    (eventually : Decision → Prop := fun _ => True) : Prop :=
  ∀ history, (∀ decision ∈ history, allowed decision) →
    match Engine.trace platform initial history with
    | .next state events =>
      let fair := FairRun platform state (fun decision => eventually decision ∧ allowed decision)
      (∃ stream, fair stream) ∧
        ∀ stream, fair stream → ∃ count,
          match run platform state stream count with
          | .next _ more => events ++ more = [.exit process status]
          | _ => False
    | _ => True

end LinuxUserPrelude
