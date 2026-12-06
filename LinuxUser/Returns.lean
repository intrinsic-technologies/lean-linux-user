import LinuxUser.Engine

namespace LinuxUser

def Returns (p : Machine.Platform) (s : KernelState) (t : Tid) (target : BitVec 64)
    (post : KernelState → Prop) : Prop :=
  s.external.current = some t ∧ ∃ n, ∀ inputs : List StepInputs, inputs.length = n →
    ∃ s' events, Engine.trace p s (inputs.map Decision.run) = .next s' events ∧ s'.external.current = some t ∧ s'.CPL = 3 ∧
      (∃ task, s'.external.task? t = some task ∧ task.phase = .user ∧ s'.RIP = target) ∧
      post s'

end LinuxUser
