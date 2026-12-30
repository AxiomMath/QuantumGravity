import QG.Scalar.Laboratory.Newton.Densities.NewtonPositionLow
import QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityIntegral

/-! Position bounds for tapered physical waves with finite Fourier support volume. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Scalar.Laboratory (newtonPoint newton_point_eq)
open QG.Scalar.Records (rotorSpatialInverse rotorSpatialInverse_ae)
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taperedFourierMap taperedFourierMap_ae complexTaper_bound from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private taperedVector from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition
open private openingAbs openingAbs_nonneg openingAbs_sq openingAbs_integrable from
  QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityIntegral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private abbrev V := PiLp 2 (fun _ : Component => ℂ)

/-- The position wave is bounded almost everywhere by the amplitude norm
times the square root of the volume of any measurable finite Fourier support set. -/
theorem broad_thin_position : ∃ C > (0 : ℝ),
    ∀ {S : Set Space3}, MeasurableSet S → volume S < ⊤ →
    ∀ {θ : Space3 → ℝ} (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) {v : Amp},
      X 2 v → (∀ k ∉ S, v k = 0) →
      ∀ᵐ b ∂volume, ‖trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert (newtonPoint v)) b‖ ≤
        C * Real.sqrt (volume.real S) * normAmp v := by
  let a := (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨a, ha, ?_⟩
  intro S hS hVol θ hθ hθ₁ v hv hs
  let q := taperedFourierMap hθ hθ₁ (weakHilbert (newtonPoint v))
  have hq : ⇑q =ᵐ[volume] taperedVector θ v := by
    simpa only [q, newton_point_eq hv] using taperedFourierMap_ae hθ hθ₁ hv
  have hBound : ∀ᵐ k ∂volume, ‖q k‖ ≤ openingAbs v k := by
    filter_upwards [hq] with k hk
    rw [hk, ← sq_le_sq₀ (norm_nonneg _) (openingAbs_nonneg v k),
      PiLp.norm_sq_eq_of_L2, openingAbs_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(θ k : ℂ) * v k i‖ ^ 2 ≤ ‖v k i‖ ^ 2
    rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (complexTaper_bound hθ₁ k) (norm_nonneg (v k i))
  obtain ⟨hOpen, hL1⟩ := openingAbs_integrable (amplitude_norm_of_X hv).1 hS hVol hs
  have hInt : Integrable ⇑q :=
    hOpen.mono' (Lp.memLp q).aestronglyMeasurable hBound
  have hRep : ⇑(rotorSpatialInverse V q) =ᵐ[volume] fun b =>
      a • ∫ k : Space3, cis ⟪k, b⟫_ℝ • q k := by
    simpa only [Lp.toLp_coeFn] using rotorSpatialInverse_ae hInt (Lp.memLp q)
  change ∀ᵐ b ∂volume, ‖rotorSpatialInverse V q b‖ ≤ _
  filter_upwards [hRep] with b hb
  rw [hb, norm_smul, Real.norm_of_nonneg ha.le, mul_assoc]
  have hWave : ‖∫ k : Space3, cis ⟪k, b⟫_ℝ • q k‖ ≤ ∫ k : Space3, ‖q k‖ := by
    simpa only [norm_smul, norm_cis_delay, one_mul] using
      norm_integral_le_integral_norm (fun k : Space3 => cis ⟪k, b⟫_ℝ • q k)
  exact mul_le_mul_of_nonneg_left
    (hWave.trans ((integral_mono_ae hInt.norm hOpen hBound).trans hL1)) ha.le

end QG.Scalar.Dynamics.Radiation
