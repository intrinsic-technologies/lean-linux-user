import LinuxUser.Step

namespace LinuxUserPrelude

open LinuxUser

def IsUserStep : Decision → Prop
  | .run _ | .reply _ | .resume _ _ => True
  | .schedule _ | .trigger _ _ | .network _ _ | .externalPipeEnd _ | .reapExternal _ => False

instance : DecidablePred IsUserStep := fun decision => by
  cases decision <;> unfold IsUserStep <;> infer_instance

def IsSchedule : Decision → Prop
  | .schedule _ => True
  | .run _ | .reply _ | .resume _ _ | .trigger _ _ | .network _ _ | .externalPipeEnd _ | .reapExternal _ => False

instance : DecidablePred IsSchedule := fun decision => by
  cases decision <;> unfold IsSchedule <;> infer_instance

def userStepCount (decisions : List Decision) : Nat :=
  (decisions.filter fun decision => decide (IsUserStep decision)).length

def SameTask (tid : Tid) : Decision → Prop
  | .schedule selected => selected = tid
  | .resume selected _ => selected = tid
  | .run _ | .reply _ => True
  | .trigger _ _ | .network _ _ | .externalPipeEnd _ | .reapExternal _ => False

def NoErrorAnswers : Decision → Prop
  | .reply answers | .resume _ answers => ∀ answer ∈ answers, match answer with
    | .error _ => False
    | .ok | .value _ | .flag _ | .bytes _ | .yield | .interrupt => True
  | .schedule _ | .run _ | .trigger _ _ | .network _ _ | .externalPipeEnd _ | .reapExternal _ => True

def SameTaskNoErrorAnswers (tid : Tid) : Decision → Prop :=
  fun decision => SameTask tid decision ∧ NoErrorAnswers decision

end LinuxUserPrelude
