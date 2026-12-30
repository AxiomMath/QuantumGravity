import QG.Scalar.Fields.Newton.Spin.NewtonTaylorList
import QG.Scalar.Fields.Newton.Spin.NewtonWindowColumn
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness

/-! The scalar choices on the actual lower-edge tapers. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialStageRadius_nonneg trialStageOmega_norm_le trialStageTheta_prime_support
  trialStageTheta_support_annulus from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option maxRecDepth 8192

open private trialWeightedGramWindowed_spec from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageGram
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

variable (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ)

local notation "ω" => omega c 1
local notation "R" => 2 * bandScale j ^ 16 / c.length
local notation "hg" => Continuous.measurable (Continuous.comp (ContDiff.continuous
  (trialPositionBump_contDiff 0)) (Continuous.const_smul continuous_id ℓ⁻¹))
local notation "hω" => trialOmega_continuous (c := c)
local notation "ht" => Continuous.comp (trialThetaAtLowerEdge_continuous F j q) hω
local notation "ht'" => Continuous.measurable (Continuous.comp (trialPrimeThetaAtLowerEdge_continuous j q) hω)
local notation "hθ" => fun k => trialThetaAtLowerEdge_range F j q (ω k)
local notation "hθ'" => fun k => trialPrimeThetaAtLowerEdge_range j q (ω k)
local notation "hgi" => trialPositionBump_scaled_integrable ℓ hℓ
local notation "hD" => isCompact_closedBall (0 : Space3) R
local notation "hSupp" => trialStageTheta_prime_support (c := c) j
  (trialPrimeThetaAtLowerEdge_support j hq)
local notation "hR" => trialStageRadius_nonneg (c := c) j
local notation "hann" => trialStageTheta_support_annulus (c := c) j (trialThetaAtLowerEdge_support F hj hq)
local notation "hIn" => fun _ hk => trialStageOmega_norm_le (c := c) j (hann hk)

variable {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)

/-- The value of the actual Taylor list, including its bias guard. -/
def newtonEdgeTaylor (a : ℝ) (ps : List TrialRealTaylorTerm) : {f : Amp // Amplitude f} → ℂ :=
  newtonTaylorList c hg ht ht' hθ hθ' hgi hD hSupp hR hIn
    (β := trialOrderedGuard a j) (by unfold trialOrderedGuard; positivity) ps

/-- One scalar formula for both measured removal Grams. -/
def newtonEdgeGram : {f : Amp // Amplitude f} → ℂ :=
  newtonGramPair c hg ht ht' hθ hθ' hgi hD hSupp hR hIn hw hwC

variable {a : ℝ} (ha : 0 < a)

private theorem window_nonneg (j : ℕ) {a : ℝ} (ha : 0 < a) :
    0 ≤ trialAnnularEnergyBudget j a + 1 :=
  add_nonneg (div_nonneg (mul_nonneg (by norm_num) ha.le) (by positivity)) zero_le_one

set_option maxHeartbeats 1200000 in
theorem newton_edge_taylor (ps : List TrialRealTaylorTerm) :
    NewtonWickColumn c j a
      (fun x _ hr => trialStageTaylorWickAtLowerEdge x F j hj ha hq hr ℓ hℓ
        (trialOrderedGuard a j) ps)
      (newtonEdgeTaylor c F j hj hq ℓ hℓ a ps) :=
  newton_taylor_list c hg ht ht' hθ hθ' hgi hD hSupp hR hIn j (fun _ hk => hann hk) ha (window_nonneg j ha)
    (fun _ hy => trialAnnularEnergyWindow_zero j hy.le)
    (β := trialOrderedGuard a j) (by unfold trialOrderedGuard; positivity) ps

set_option maxHeartbeats 1200000 in
theorem newton_edge_gram (hw₀ : ∀ k, w k ∈ Icc 0 M) :
    NewtonWickColumn c j a
      (fun x _ hr => newtonWindowGram x F j hj ha hq hr ℓ hℓ hw hwC)
      (newtonEdgeGram c F j hj hq ℓ hℓ hw hwC) ∧
    ∀ (x : Realized c) (r : ℝ) (hr : 1 ≤ r),
      IsSelfAdjoint (newtonWindowGram x F j hj ha hq hr ℓ hℓ hw hwC) := by
  refine ⟨newton_gram_pair c hg ht ht' hθ hθ' hgi hD hSupp hR hIn hw hwC j (fun _ hk => hann hk)
    ha (window_nonneg j ha) (fun _ hy => trialAnnularEnergyWindow_zero j hy.le) hw₀,?_⟩
  intro x r hr
  exact (trialWeightedGramWindowed_spec x (trialPhysicalAnnulus_measurable c j 1)
    hg ht ht' hθ hθ' hgi hD hSupp hR hIn hr (window_nonneg j ha) (trialAnnularEnergyWindow j a)
    hw hwC (trialAnnularEnergyWindow_bound j a) hw₀ (trialPhysicalLogCutoff c)).1

end QG.Scalar.Fields
