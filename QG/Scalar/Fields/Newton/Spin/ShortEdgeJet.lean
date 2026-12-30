import QG.Scalar.Fields.Newton.Spin.ShortTaylorJetList
import QG.Scalar.Fields.Newton.Spin.NewtonEdgeWick

/-! The guarded Taylor list and signed Grams use the literal
localization and the same displacement scale at the two edges. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialStageRadius_nonneg trialStageOmega_norm_le trialStageTheta_prime_support
  trialStageTheta_support_annulus from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private window_nonneg from QG.Scalar.Fields.Newton.Spin.NewtonEdgeWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable (order : ℕ) (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ) {a : ℝ} (ha : 0 < a)

local notation "x" => RadialRegistration.base c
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

theorem short_edge_taylor_jet (ps : List TrialRealTaylorTerm) :
    ShortWickJet order c j a
      (fun _ hr => trialStageTaylorWickAtLowerEdge x F j hj ha hq hr ℓ hℓ
        (trialOrderedGuard a j) ps)
      (newtonEdgeTaylor c F j hj hq ℓ hℓ a ps) :=
  short_taylor_jet_list order c hg ht ht' hθ hθ' hgi hD hSupp hR hIn j (fun _ hk => hann hk)
    ha (window_nonneg j ha) (fun _ hy => trialAnnularEnergyWindow_zero j hy.le)
    (β := trialOrderedGuard a j) (by unfold trialOrderedGuard; positivity) ps

theorem short_edge_gram_jet {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w)
    (hwC : ∀ k, |w k| ≤ M) (hw₀ : ∀ k, w k ∈ Icc 0 M) :
    ShortWickJet order c j a
      (fun _ hr => newtonWindowGram x F j hj ha hq hr ℓ hℓ hw hwC)
      (newtonEdgeGram c F j hj hq ℓ hℓ hw hwC) :=
  short_gram_jet order c hg ht ht' hθ hθ' hgi hD hSupp hR hIn hw hwC j (fun _ hk => hann hk)
    ha (window_nonneg j ha) (fun _ hy => trialAnnularEnergyWindow_zero j hy.le) hw₀

end QG.Scalar.Fields
