import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledGramStage

noncomputable section
namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Witness Scattering Canonical.CellRegion
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} (σ : Comparison completedHilbert)
  {F : Profiles} {a : ℝ} {ha : 0 < a} {C₀ b₀ ε : ℝ}
  {j : ℕ} {hj : 3 ≤ j} {b : ℝ} {hb : 0 < b} {hbj : b ≤ (j : ℝ)^18}
  {L : ℝ} {hL : 0 < L} {ps : List TrialRealTaylorTerm}
  (S : TrialOrderedGramStageData (base c) F ha C₀ b₀ ε hj hb hbj hL ps)

/-- The choice before comparison determines the same polynomials, onset,
and physical estimates on every registered free copy. -/
def apertureComparison :
    TrialOrderedGramStageData (before c σ) F ha C₀ b₀ ε hj hb hbj hL ps :=
  ⟨S.saturation, S.slack, S.onset, S.onset_le, S.saturation_zero,
    S.saturation_jets, S.slack_jets, S.physical⟩

theorem apertureComparison_controls (h : S.controls) : (apertureComparison σ S).controls := by
  exact h

end QG.Scalar.Dynamics.Einstein
