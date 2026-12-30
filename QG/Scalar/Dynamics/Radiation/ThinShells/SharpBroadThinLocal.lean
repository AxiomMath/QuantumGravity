import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinPosition
import QG.Scalar.Fields.Newton.Angular.NewtonBumpLimit
import QG.Scalar.Laboratory.Newton.Densities.NewtonPositionVolume
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

/-! Finite Fourier support bounds for installed center localization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Laboratory (newtonPoint newton_position_bump_volume)
open QG.Scalar.Fields (newton_bump_bound)
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The installed localizer gains the square root of the incident Fourier
support volume and incurs the L² cost of the translated position bump. -/
theorem broad_thin_local : ∃ C > (0 : ℝ), ∀ {S : Set Space3}, MeasurableSet S → volume S < ⊤ →
    ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ} (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ {v : Amp}, X 2 v → (∀ k ∉ S, v k = 0) → ∀ b : Space3,
      weakNorm (L.localize b (newtonPoint v)) ≤
        C * (ℓ * Real.sqrt ℓ) * Real.sqrt (volume.real S) * normAmp v := by
  obtain ⟨K, hK, hPosition⟩ := broad_thin_position
  obtain ⟨B, hB, hVolume⟩ := newton_position_bump_volume
  obtain ⟨D, _, hBump⟩ := newton_bump_bound
  refine ⟨K * B, mul_pos hK hB, ?_⟩
  intro S hS hVol θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ v hv hs b
  let f := trialEinsteinPositionBump trialPositionBump ℓ b
  let p := trialEinsteinTaperedPosition hθ (taper_abs hθ₁) (weakHilbert (newtonPoint v))
  let w := trialEinsteinCenterMultiply f p
  let T := trialEinsteinTaperedPosition hθ' (taper_abs hθ'₁)
  let P := K * Real.sqrt (volume.real S) * normAmp v
  have hf : trialEinsteinMultiplierBound f D := hBump ℓ hℓ b
  obtain ⟨hWindow, hWindowNorm⟩ :
      ∃ hWindow : MemLp f 2 volume, ‖hWindow.toLp f‖ ≤ B * (ℓ * Real.sqrt ℓ) :=
    (hVolume hℓ b).2.2
  have hMeas : Measurable (fun x : Space3 => trialPositionBump (ℓ⁻¹ • x)) :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul ℓ⁻¹)).measurable
  have hAbs (x : Space3) : |trialPositionBump (ℓ⁻¹ • x)| ≤ 1 :=
    (abs_of_nonneg (trialPositionBump_range _).1).trans_le (trialPositionBump_range _).2
  have hFactor : weakHilbert (L.localize b (newtonPoint v)) =
      hilbertFreeSpace.starProjection (T.adjoint w) :=
    trialEinsteinInstalledLocalizer_eq L hMeas hAbs
      (trialPositionBump_scaled_integrable ℓ (zero_lt_one.trans_le hℓ))
      hθ hθ₁ hθR hθ' hθ'₁ b hf (newtonPoint v)
  have hT : ‖T.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact trialEinsteinTaperedPosition_norm hθ' (taper_abs hθ'₁)
  have hOutput : weakNorm (L.localize b (newtonPoint v)) ≤ ‖w‖ := by
    unfold weakNorm
    rw [hFactor]
    exact (hilbertFreeSpace.norm_starProjection_apply_le _).trans
      ((T.adjoint.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans_eq (one_mul _)))
  have hp : ∀ᵐ x ∂volume, ‖p x‖ ≤ P :=
    hPosition hS hVol hθ (taper_abs hθ₁) hv hs
  have hw : ‖w‖ ≤ P * ‖hWindow.toLp f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [trialEinsteinCenterMultiply_ae hf p, hWindow.coeFn_toLp, hp] with x hx hfx hpx
    rw [show w x = f x • p x from hx, hfx, norm_smul, mul_comm ‖f x‖]
    exact mul_le_mul_of_nonneg_right hpx (norm_nonneg _)
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hK.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  calc
    _ ≤ P * ‖hWindow.toLp f‖ := hOutput.trans hw
    _ ≤ P * (B * (ℓ * Real.sqrt ℓ)) := mul_le_mul_of_nonneg_left hWindowNorm hP
    _ = _ := by dsimp only [P]; ring

end QG.Scalar.Dynamics.Radiation
