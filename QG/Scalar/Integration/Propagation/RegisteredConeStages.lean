import QG.Scalar.Integration.Propagation.RegisteredConeTolerance
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledGramStage
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedEinsteinSetup

/-! Choose the angular tolerance after the two physical polynomials.
Only the exterior angular cut uses it. Both lower-edge Wick operators
and the inner signed Gram word use the original radial tapers. -/

noncomputable section

open Filter Set
open scoped Polynomial

namespace QG.Scalar.Integration.RegisteredContinuation

open Canonical.CellRegion ScalarModel Scattering

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

section Stage

variable {c : Constants} {x : Realized c}
    (ε : ℕ → ℝ) (mono : Antitone ε) (positive : ∀ j, 0 < ε j)
    (small : ∀ j, ε j ≤ trialProfiles.epsilon j)
    {a : ℝ} {ha : 0 < a} {C₀ b₀ loss : ℝ}
    {j : ℕ} {hj : 3 ≤ j} {b : ℝ} {hb : 0 < b} {hbj : b ≤ (j : ℝ)^18}
    {L : ℝ} {hL : 0 < L} {ps : List TrialRealTaylorTerm}
    (S : TrialOrderedGramStageData x trialProfiles ha C₀ b₀ loss hj hb hbj hL ps)

local notation "F" => coneProfiles ε mono positive small

/-- Equality at the operator level, at every radius and on all
occupations, before putting on the exterior factors. -/
theorem coneGramSoft_eq {r : ℝ} (hr : 1 ≤ r) :
    trialOrderedGramSoft x F j hj ha hr hb hbj S.saturation S.slack L hL ps =
    trialOrderedGramSoft x trialProfiles j hj ha hr hb hbj S.saturation S.slack L hL ps := by
  rfl

/-- Carry the two polynomials and their original onset to the
smaller angular tolerance. -/
def coneStage : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hL ps where
  saturation := S.saturation
  slack := S.slack
  onset := S.onset
  onset_le := S.onset_le
  saturation_zero := S.saturation_zero
  saturation_jets := S.saturation_jets
  slack_jets := S.slack_jets
  physical r hr := by
    rw [coneGramSoft_eq ε mono positive small S (S.onset_le.trans hr)]
    exact S.physical r hr

theorem coneStage_controls (h : S.controls) : (coneStage ε mono positive small S).controls := h

end Stage

/-- Apply the shell price to the actual controlled Einstein polynomials.
The fixed-stage constants and near-zero thresholds may depend on both
polynomials, the localization width and the full preceding selection. -/
theorem exists_cone_stages {c : Constants} {x : Realized c}
    {a C₀ b₀ loss : ℝ} {ha : 0 < a} {b L : ℕ → ℝ}
    {J : ℕ} {hJ : 3 ≤ J} {hb : ∀ j ≥ J, 0 < b j}
    {hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18} {hL : ∀ j ≥ J, 0 < L j}
    (S : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x trialProfiles ha C₀ b₀ loss (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hL j j.property) (trialOrderedEinsteinTerms c j))
    (ctrl : ∀ j, (S j).controls)
    (C cap : {j : ℕ // J ≤ j} → ℝ) (hcap : ∀ j, 0 < cap j) :
    ∃ (F : Profiles) (T : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x F ha C₀ b₀ loss (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hL j j.property) (trialOrderedEinsteinTerms c j)),
      F.step = trialProfiles.step ∧ F.turn = trialProfiles.turn ∧ F.lambda = trialProfiles.lambda ∧
      F.epsilon ≤ trialProfiles.epsilon ∧
      ∀ j, (T j).controls ∧ (T j).saturation = (S j).saturation ∧
        (T j).slack = (S j).slack ∧ (T j).onset = (S j).onset ∧
        F.epsilon j < cap j ∧
        ∀ t, 0 < t → t ≤ F.epsilon j →
          C j * Real.sqrt t * Real.log (2 / t) ^ 2 ≤ coneJetPrice j := by
  let key (j : ℕ) : {j : ℕ // J ≤ j} := ⟨max J j, le_max_left _ _⟩
  obtain ⟨ε, mono, pos, small, near, paid⟩ :=
    exists_cone_tolerance (C ∘ key) (cap ∘ key) (fun j => hcap (key j))
  have hkey (j : {j : ℕ // J ≤ j}) : key j = j := Subtype.ext (max_eq_right j.property)
  refine ⟨coneProfiles ε mono pos small, fun j => coneStage ε mono pos small (S j),
    rfl, rfl, rfl, small, fun j =>
    ⟨coneStage_controls ε mono pos small _ (ctrl j), rfl, rfl, rfl, ?_, ?_⟩⟩
  · simpa only [coneProfiles, Function.comp_apply, hkey] using near j
  · simpa only [coneProfiles, Function.comp_apply, hkey] using paid j

end QG.Scalar.Integration.RegisteredContinuation
