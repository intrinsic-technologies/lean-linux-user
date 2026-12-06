import LinuxUserPrelude.Execution.Decisions
import LinuxUser.Engine

namespace LinuxUserPrelude

open LinuxUser

def decisionsBefore (decisions : Nat → Decision) (count : Nat) : List Decision :=
  (List.range count).map decisions

def run (platform : Machine.Platform) (initial : KernelState) (decisions : Nat → Decision)
    (n : Nat) : Step.Result :=
  Engine.trace platform initial (decisionsBefore decisions n)

end LinuxUserPrelude
