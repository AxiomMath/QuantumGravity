import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialProfiles

/-! Proofs for the inner operators use the radial profiles at any installed tolerance. -/

noncomputable section

namespace QG.Scalar.Fields

open Canonical.CellRegion

/-- Keep the installed angular tolerance and use the standard radial profiles. -/
def highInnerTrialProfiles (F : Profiles) : Profiles :=
  { trialProfiles with
    epsilon := F.epsilon
    epsilon_pos := F.epsilon_pos
    epsilon_decreasing := F.epsilon_decreasing
    epsilon_limit := F.epsilon_limit
    epsilon_small := F.epsilon_small }

/-- The three radial profiles determine the remaining data once the tolerance is fixed. -/
theorem high_inner_trial_profiles (F : Profiles)
    (hStep : F.step = trialProfiles.step) (hTurn : F.turn = trialProfiles.turn)
    (hLambda : F.lambda = trialProfiles.lambda) :
    F = highInnerTrialProfiles F := by
  rcases F with ⟨step, _, _, _, _, _, turn, _, _, _, _, _, lambda, _, _, _, _, ε, _, _, _, _⟩
  change step = trialProfiles.step at hStep
  change turn = trialProfiles.turn at hTurn
  change lambda = trialProfiles.lambda at hLambda
  subst step turn lambda
  rfl

end QG.Scalar.Fields
