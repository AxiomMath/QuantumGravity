import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

/-! Bounded inverse Fourier evaluation for the tapered center wave. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Geometry.Dirichlet
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_coordinates from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- Compact momentum support makes evaluation of the tapered inverse Fourier
wave a continuous real-linear map on the strong physical phase space. -/
theorem newton_center_wave {θ : Space3 → ℝ} {R : ℝ}
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) (b : Space3) :
    ∃ W : ↥freeSpace →L[ℝ] PiLp 2 (fun _ : Component => ℂ), ∀ {y : Amp} (hy : X 2 y) d,
      (W (trialStrongPoint hy)).ofLp d =
        (trialFourierScale : ℂ) * ∫ k, cis ⟪b, k⟫_ℝ * ((θ k : ℂ) * y k d) := by
  let κ (k : Space3) := conj (cis ⟪b, k⟫_ℝ * (θ k : ℂ))
  have hCis : Continuous (fun k : Space3 => cis ⟪b, k⟫_ℝ) := by
    unfold cis
    fun_prop
  have hm : Measurable κ := Complex.continuous_conj.measurable.comp
    (hCis.measurable.mul (Complex.continuous_ofReal.measurable.comp hθ))
  have hSupp : HasCompactSupport κ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) R)
    intro k hk
    by_contra h
    exact hk (by simp [κ, hθR k h])
  have hκ : MemLp κ 2 volume := hSupp.memLp_of_bound hm.aestronglyMeasurable 1 <|
    ae_of_all _ fun k => by
      simpa only [κ, Complex.norm_conj, norm_mul, norm_cis_delay, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hθ₁ k).1] using (hθ₁ k).2
  let K := hκ.toLp κ
  let L : Lp ℂ 2 (volume : Measure Space3) →L[ℝ] ℂ :=
    ((trialFourierScale : ℂ) • innerSL ℂ K).restrictScalars ℝ
  let W : ↥freeSpace →L[ℝ] PiLp 2 (fun _ : Component => ℂ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Component => ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun d =>
        L.comp ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Component => Lp ℂ 2 (volume : Measure Space3)) d).comp
          weakHilbert))
  refine ⟨W, ?_⟩
  intro y hy d
  change (trialFourierScale : ℂ) * ⟪K, (weakHilbert (trialStrongPoint hy)).ofLp d⟫_ℂ = _
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hκ.coeFn_toLp, weakHilbert_coordinates hy d] with k hk hyk
  rw [hk, hyk, RCLike.inner_apply']
  simp [κ, mul_assoc, mul_comm]

end QG.Scalar.Fields
