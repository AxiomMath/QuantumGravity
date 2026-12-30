import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterGram
import QG.Scalar.Fields.Newton.Spin.NewtonEdgeMass

/-! Identity of the two lower-edge removal Grams on the strong physical phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
  Geometry.Dirichlet

open private trialStageRadius_nonneg trialStageOmega_norm_le trialStageTheta_prime_support
  trialStageTheta_support_annulus from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

variable (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ)
    {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)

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
local notation "L" => newtonEdgeOperators c F j hj hq ℓ hℓ

theorem newton_edge_gram_continuous (hℓ₁ : 1 ≤ ℓ) : Continuous (newtonCenterGram L hw hwC) :=
  newtonCenterGram_continuous L hw hwC (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one hℓ₁
    (edgeTaper_measurable c F j) hθ (edgeTaper_zero c F j hj hq) (edgePrimeTaper_measurable c j) hθ'

set_option maxHeartbeats 1400000 in
private theorem compact_edge_gram {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hfc : ∀ d, Continuous (fun k => f k d))
    (hfs : ∀ d, HasCompactSupport (fun k => f k d)) :
    newtonEdgeGram c F j hj hq ℓ hℓ hw hwC ⟨f, hf⟩ =
      (newtonCenterGram L hw hwC (trialStrongPoint hy) : ℂ) := by
  have hGram := newton_gram_integral c hg ht ht' hθ hθ' hgi hD hSupp hR hIn hf hfc hfs
    (fun b => ((L).localize_apply b hy).choose) hw hwC
  exact hGram.2.trans (newtonCenterGram_physical L hw hwC hy).symm

set_option maxHeartbeats 1400000 in
/-- Both weighted removal Grams are their physical strong-phase integrals
on every order-two energy amplitude. -/
theorem newton_edge_gram_mass (hℓ₁ : 1 ≤ ℓ) {f : Amp} (hf : Amplitude f)
    (hy : X 2 (toEnergy c f)) :
    newtonEdgeGram c F j hj hq ℓ hℓ hw hwC ⟨f, hf⟩ =
      (newtonCenterGram L hw hwC (trialStrongPoint hy) : ℂ) := by
  obtain ⟨u, hu, hc, hs, hAmp, hStrong⟩ := newton_strong_approximation c hf hy
  have hCont := newton_edge_gram_continuous c F j hj hq ℓ hℓ hw hwC hℓ₁
  have h₁ := newton_gram_pair_tendsto c hg ht ht' hθ hθ' hgi hD hSupp hR hIn hw hwC u ⟨f, hf⟩ hAmp
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp ((hCont.tendsto _).comp hStrong)
  exact tendsto_nhds_unique (h₁.congr fun n =>
    compact_edge_gram c F j hj hq ℓ hℓ hw hwC (u n).property (hu n) (hc n) (hs n)) h₂

end QG.Scalar.Laboratory
