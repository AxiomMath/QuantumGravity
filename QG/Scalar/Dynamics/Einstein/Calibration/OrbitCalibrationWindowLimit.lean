import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationTaylorTail
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong convergence of the expanding scalar calibration window. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Scattering Scattering.ParticleCalibration
open Records (rotorSpatialInverse)
open private trialLocalScalarMultiplier from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFourierNorm
open private scalarRadianForward from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalFourier
open private complexAngularForward from QG.Scalar.Fields.Peierls.WaitAngularInverse
open private trialLp_norm_sq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialColumnHilbert

set_option autoImplicit false

private theorem calibration_patch_abs_le_one (ℓ : ℝ) (k : Space3) : |patch ℓ k| ≤ 1 :=
  (abs_of_nonneg (trialPositionBump_range _).1).trans_le (trialPositionBump_range _).2

private theorem calibration_patch_eventually_one (p k : Space3) :
    ∀ᶠ ℓ : ℝ in atTop, patch ℓ (k - p) = 1 := by
  filter_upwards [eventually_ge_atTop (max 1 ‖k - p‖)] with ℓ hℓ
  have hL : 0 < ℓ := zero_lt_one.trans_le ((le_max_left _ _).trans hℓ)
  unfold patch
  apply trialPositionBump_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← div_eq_inv_mul]
  exact (div_le_one hL).mpr ((le_max_right _ _).trans hℓ)

private theorem calibration_patch_spatial_tendsto (p : Space3) (u : WaveFourierL2) :
    Tendsto (fun ℓ : ℝ => trialLocalScalarMultiplier (patch_measurable ℓ)
      (calibration_patch_abs_le_one ℓ) p u) atTop (𝓝 u) := by
  let V (ℓ : ℝ) := trialLocalScalarMultiplier (patch_measurable ℓ)
    (calibration_patch_abs_le_one ℓ) p u
  let d (ℓ : ℝ) (k : Space3) := (patch ℓ (k - p) - 1) • u k
  have hRep (ℓ : ℝ) : ⇑(V ℓ - u) =ᵐ[volume] d ℓ := by
    have hV : ⇑(V ℓ) =ᵐ[volume] fun k => (patch ℓ (k - p) : ℂ) * u k :=
      waveL2Multiplier_ae _ _ u
    filter_upwards [Lp.coeFn_sub (V ℓ) u, hV] with k hk hv
    rw [hk, Pi.sub_apply, hv]
    simp only [d, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have hSq (ℓ : ℝ) : ‖V ℓ - u‖ ^ 2 = ∫ k, ‖d ℓ k‖ ^ 2 := by
    rw [trialLp_norm_sq]
    exact integral_congr_ae ((hRep ℓ).mono fun _ hk => congrArg (fun w : ℂ => ‖w‖ ^ 2) hk)
  have hMeas (ℓ : ℝ) : AEStronglyMeasurable (fun k => ‖d ℓ k‖ ^ 2) volume :=
    (((patch_measurable ℓ).comp (measurable_id.sub_const p)).aestronglyMeasurable.sub
      aestronglyMeasurable_const |>.smul (Lp.aestronglyMeasurable u)).norm.pow 2
  have hBound (ℓ : ℝ) (k : Space3) : ‖‖d ℓ k‖ ^ 2‖ ≤ ‖u k‖ ^ 2 := by
    have hr := trialPositionBump_range (ℓ⁻¹ • (k - p))
    change patch ℓ (k - p) ∈ Set.Icc 0 1 at hr
    have hDiff : ‖patch ℓ (k - p) - 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith only [hr.1]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖(patch ℓ (k-p) - 1) • u k‖ ≤ ‖u k‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hDiff
  have hZero : ∀ᵐ k ∂volume, Tendsto (fun ℓ : ℝ => ‖d ℓ k‖ ^ 2) atTop
      (𝓝 ((fun _ => (0 : ℝ)) k)) := by
    apply ae_of_all
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [calibration_patch_eventually_one p k] with ℓ hℓ
    simp [d, hℓ]
  have hInt : Tendsto (fun ℓ : ℝ => ∫ k, ‖d ℓ k‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun k => ‖u k‖ ^ 2) (Eventually.of_forall hMeas)
      (Eventually.of_forall fun ℓ => ae_of_all _ (hBound ℓ))
      ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) hZero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hInt
  simpa only [Function.comp_def, ← hSq, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hs

/-- The scalar radian Fourier window tends strongly to the identity for
every fixed centre and every scalar physical L² input. -/
theorem orbit_calibration_window_tendsto (p : Space3) (v : WaveFourierL2) :
    Tendsto (fun ℓ : ℝ => trialLocalScalarWindow (patch_measurable ℓ)
      (calibration_patch_abs_le_one ℓ) p v) atTop (𝓝 v) := by
  let u := rotorSpatialInverse ℂ v
  have h := (complexAngularForward.continuous.tendsto u).comp (calibration_patch_spatial_tendsto p u)
  have he : complexAngularForward u = v := by
    rw [scalarRadianForward, LinearIsometryEquiv.symm_apply_apply]
  rw [he] at h
  exact h

end QG.Scalar.Dynamics.Einstein
