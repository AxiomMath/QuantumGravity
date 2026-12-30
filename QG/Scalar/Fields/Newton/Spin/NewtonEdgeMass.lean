import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
import QG.Scalar.Fields.Newton.Spin.NewtonTaylorIntegral
import QG.Scalar.Fields.Newton.Spin.NewtonTaylorDensity
import QG.Scalar.Fields.Newton.Spin.NewtonStrongApproximation
import QG.Scalar.Fields.Newton.Spin.NewtonSpinContinuity
import QG.Scalar.Fields.Newton.Spin.NewtonEdgeWick
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedEinsteinSetup

/-! Identification of the actual lower-edge Wick scalar with the physical center mass. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialStageRadius_nonneg trialStageOmega_norm_le trialStageTheta_prime_support
  trialStageTheta_support_annulus from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

variable (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ) (a : ℝ)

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
local notation "ps" => trialOrderedEinsteinTerms c j
local notation "L" => newtonEdgeOperators c F j hj hq ℓ hℓ
local notation "mass" => trialEinsteinCenterMass L c (j^4-2) (trialOrderedStageBeta a j)

set_option maxHeartbeats 1400000 in
private theorem compact_edge_mass {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hfc : ∀ d, Continuous (fun k => f k d))
    (hfs : ∀ d, HasCompactSupport (fun k => f k d)) :
    newtonEdgeTaylor c F j hj hq ℓ hℓ a ps ⟨f,hf⟩ = (mass (trialStrongPoint hy) : ℂ) := by
  have hN : j^4 - 2 + 2 = j^4 :=
    Nat.sub_add_cancel ((by decide : 2 ≤ 3^4).trans (Nat.pow_le_pow_left hj 4))
  have hβ : 0 ≤ trialOrderedGuard a j := by unfold trialOrderedGuard; positivity
  have hList := newton_taylor_integral c hg ht ht' hθ hθ' hgi hD hSupp hR hIn hf hfc hfs
    (fun b => ((L).localize_apply b hy).choose) hβ ps
  refine hList.2.trans ?_
  rw [trialEinsteinCenterMass_physical L c a j _ hN hy, trialEinsteinLocalizedMass,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with b
  obtain ⟨hl,_,hs⟩ := (L).localize_apply b hy
  conv_rhs => rw [Complex.ofReal_mul]
  rw [Complex.ofReal_mul, mul_assoc]
  exact congrArg (fun t => (newtonPositionIntensity
    (fun k => trialThetaAtLowerEdge F j q (ω k)) (toEnergy c f) b : ℂ) * t)
    (newton_taylor_density c R a j b hl hs)

set_option maxHeartbeats 1400000 in
/-- The list is continuous in the amplitude and the center mass is continuous
in the strong energy phase. Approximate both through the same amplitudes. -/
theorem newton_edge_mass (hℓ₁ : 1 ≤ ℓ) {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f)) :
    newtonEdgeTaylor c F j hj hq ℓ hℓ a ps ⟨f,hf⟩ = (mass (trialStrongPoint hy) : ℂ) := by
  obtain ⟨u,hu,hc,hs,hAmp,hStrong⟩ := newton_strong_approximation c hf hy
  obtain ⟨_,_,_,_,_,_,hMass⟩ := newton_edge_operators c
  have hCont := (hMass F j hj hq ℓ hℓ hℓ₁ (j^4-2) (trialOrderedStageBeta a j)).1
  have h₁ := newton_taylor_list_tendsto c hg ht ht' hθ hθ' hgi hD hSupp hR hIn
    (β := trialOrderedGuard a j) (by unfold trialOrderedGuard; positivity) ps u ⟨f,hf⟩ hAmp
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp ((hCont.tendsto _).comp hStrong)
  exact tendsto_nhds_unique (h₁.congr fun n =>
    compact_edge_mass c F j hj hq ℓ hℓ a (u n).property (hu n) (hc n) (hs n)) h₂

end QG.Scalar.Fields
