import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanForcingDerivative
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanRelativeTail

/-! Separate the physical mean forcing, Fourier cutoff and time compression
at the value and ordinary spatial derivative levels. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem abs_carrierPhaseMean_le {P M : ℝ} (hP : 0 < P)
    (f : ℝ → ℝ) (hf : ∀ θ ∈ uIoc 0 P, |f θ| ≤ M) :
    |carrierPhaseMean P f| ≤ M := by
  rw [carrierPhaseMean, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hP] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P) (C := M)
      (f := f) fun θ hθ => by simpa only [Real.norm_eq_abs] using hf θ hθ)

/-- Pointwise bounds on a forcing density and its first three ordinary
spatial derivatives pass to the physical phase mean. The operator norm
uses the Euclidean coordinate axes and hence costs at most three times
the common directional bound. -/
theorem carrierPhaseMean_value_and_gradient_le {P M N : ℝ} (hP : 0 < P)
    (x : Space3) (f : Space3 → ℝ) (hf : DifferentiableAt ℝ f x)
    (F : Space3 × ℝ → ℝ) (D : Axis → ℝ × ℝ → ℝ)
    (hF : Continuous F) (hD : ∀ i, Continuous (D i))
    (hmean : ∀ y, f y = carrierPhaseMean P (fun θ => F (y, θ)))
    (hDer : ∀ i r θ, HasDerivAt (fun s => F (x + s • axis i, θ)) (D i (r, θ)) r)
    (hM : ∀ θ ∈ uIoc 0 P, |F (x, θ)| ≤ M)
    (hN : ∀ i (θ : ℝ), θ ∈ uIoc 0 P → |D i (0, θ)| ≤ N) :
    |f x| ≤ M ∧ ‖fderiv ℝ f x‖ ≤ 3 * N := by
  have hAxis (i : Axis) : ‖fderiv ℝ f x (axis i)‖ ≤ N := by
    let Fi (p : ℝ × ℝ) := F (x + p.1 • axis i, p.2)
    have hPi : Continuous (fun p : ℝ × ℝ => (x + p.1 • axis i, p.2)) := by fun_prop
    have hPhase := hasDerivAt_carrierPhaseMean P 0 Fi (D i) (hF.comp hPi) (hD i) (hDer i)
    have hEq : (fun r : ℝ => f (x + r • axis i)) =ᶠ[𝓝 0]
        fun r => carrierPhaseMean P (fun θ => Fi (r, θ)) :=
      .of_forall fun r => hmean (x + r • axis i)
    have hPath : HasDerivAt (fun r : ℝ => x + r • axis i) (axis i) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x
    have hFD : HasDerivAt (fun r : ℝ => f (x + r • axis i)) (fderiv ℝ f x (axis i)) 0 := by
      simpa only [Function.comp_def] using
        hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hPath (by simp)
    rw [Real.norm_eq_abs, hFD.deriv.symm.trans (hPhase.congr_of_eventuallyEq hEq).deriv]
    exact abs_carrierPhaseMean_le hP _ (hN i)
  constructor
  · rw [hmean]
    exact abs_carrierPhaseMean_le hP _ hM
  · have hN₀ := (norm_nonneg _).trans (hAxis (0 : Axis))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    calc
      ‖fderiv ℝ f x y‖ = ‖∑ i : Axis, fderiv ℝ f x (y i • axis i)‖ := by
        rw [← map_sum, QG.Geometry.axis_sum]
      _ ≤ ∑ i : Axis, ‖fderiv ℝ f x (y i • axis i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Axis, ‖y‖ * N := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul, norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le y i) (hAxis i) (norm_nonneg _) (norm_nonneg _)
      _ = 3 * N * ‖y‖ := by simp [Axis, nsmul_eq_mul]; ring

private theorem contDiff_one_carrierMeanReadout {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h₁ : modeSourceNorm 1 1 f < ∞) :
    ContDiff ℝ 1 (carrierMeanReadout f) := by
  let g := carrierMeanMode f
  have hg := carrierMeanMode_measurable hf
  have hg₁ : modeSourceNorm 1 1 g < ∞ :=
    (modeSourceNorm_mean_le 1 1 hf).trans_lt h₁
  have hg₀ := (modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 g).trans_lt hg₁
  have hi : Integrable (fun p : PhaseFrequency => g p.1 p.2) phaseFrequencyMeasure := by
    simpa only [weightedMode, auxModeWeight, pow_zero, Complex.ofReal_one, one_mul] using
      modeIntegrable_phaseFrequency hg hg₀
  rw [show carrierMeanReadout f = evalMode 0 g 0 from
    funext fun x => (evalMode_carrierMeanMode 0 0 f x).symm]
  exact contDiff_one_evalMode 0 0 hg hi (phaseFrequency_firstMoment 0 hg hg₁)

private theorem norm_reCLM_comp_le (L : Space3 →L[ℝ] ℂ) : ‖Complex.reCLM.comp L‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Real.norm_eq_abs] using
    (Complex.abs_re_le_norm (L z)).trans (L.le_opNorm z)

/-- Spatial differentiation preserves the exact decomposition of the cutoff
source into physical phase mean, projection tail and time compression defect.
The ordinary cylindrical Fourier bound is used for differentiability. -/
theorem carrierRealMean_source_bounds_of_defects (n : ℕ) (x : Space3) (F U : CylinderL2)
    (hU : eLpNorm (cylinderWeightedMode 4 (fun l k => U (l,k))) 2 phaseFrequencyMeasure < ∞)
    (M N E₀ E₁ J : ℝ)
    (hM : |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ M)
    (hN : ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤ N)
    (hE₀ : |carrierRealMean n (fun _ => F - U) 0 x| ≤ E₀)
    (hE₁ : ‖carrierCutRealMeanGradient n (fun _ => F - U) (0,x)‖ ≤ E₁)
    (hJ₀ : ‖carrierMeanReadout (fun l k => (cylinderCut n U - U) (l,k)) x‖ ≤ J)
    (hJ₁ : ‖fderiv ℝ (carrierMeanReadout (fun l k => (cylinderCut n U - U) (l,k))) x‖ ≤ J) :
    |carrierRealMean n (fun _ => F) 0 x| ≤ M + J + E₀ ∧
      ‖carrierCutRealMeanGradient n (fun _ => F) (0,x)‖ ≤ N + J + E₁ := by
  let u : ModeDensity := fun l k => U (l,k)
  let d : ModeDensity := fun l k => (cylinderCut n U - U) (l,k)
  have hu (l : ℤ) : Measurable (u l) :=
    (Lp.stronglyMeasurable U).measurable.comp (measurable_const.prodMk measurable_id)
  have hd (l : ℤ) : Measurable (d l) :=
    (Lp.stronglyMeasurable (cylinderCut n U - U)).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hu₂ := (developedSource_prices_finite_of_cylinderL2 2 hu hU).1
  have hu₁ := (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 u).trans_lt hu₂
  have hdW : eLpNorm (cylinderWeightedMode 3 d) 2 phaseFrequencyMeasure < ∞ :=
    (eLpNorm_cylinderWeightedMode_cut_sub_le n 3 1 U).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU)
  have hd₁ := (developedSource_prices_finite_of_cylinderL2 1 hd hdW).1
  have huInt : Integrable (u 0) volume := by
    have h : eLpNorm (weightedMode 0 u 0) 1 volume < ∞ :=
      (ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 0 u l) 1 volume) 0).trans_lt
        ((modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 u).trans_lt hu₁)
    have he : weightedMode 0 u 0 = u 0 := by
      funext k
      simp [weightedMode, auxModeWeight]
    rwa [he, ← memLp_iff, memLp_one_iff_integrable] at h
  have heq (y : Space3) : carrierRealMean n (fun _ => F) 0 y =
      (carrierMeanReadout u y).re + (carrierMeanReadout d y).re +
      carrierRealMean n (fun _ => F - U) 0 y := by
    simp only [carrierRealMean, carrierCutMeanReadout_eq_source_add_defects n y F U huInt,
      Complex.add_re, u, d]
  constructor
  · rw [heq]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hM ((Complex.abs_re_le_norm _).trans hJ₀))) hE₀)
  · have huD := ((contDiff_one_carrierMeanReadout hu hu₁).differentiable one_ne_zero x).hasFDerivAt
    have hdD := ((contDiff_one_carrierMeanReadout hd hd₁).differentiable one_ne_zero x).hasFDerivAt
    have huR := Complex.reCLM.hasFDerivAt.comp x huD
    have hdR := Complex.reCLM.hasFDerivAt.comp x hdD
    have hCrow := hasFDerivAt_carrierRealMean_space n (fun _ => F - U) 0 x
    have hD := ((huR.add hdR).add hCrow).congr_of_eventuallyEq (.of_forall heq)
    rw [← (hasFDerivAt_carrierRealMean_space n (fun _ => F) 0 x).fderiv, hD.fderiv]
    apply (norm_add_le _ _).trans
    apply add_le_add _ hE₁
    apply (norm_add_le _ _).trans
    change ‖fderiv ℝ (Complex.reCLM ∘ carrierMeanReadout u) x‖ ≤ N at hN
    rw [huR.fderiv] at hN
    exact add_le_add hN ((norm_reCLM_comp_le _).trans hJ₁)

/-- For each fixed weak scale, one cutoff threshold works simultaneously
for the mean of every forcing with the stated common Fourier bound and
for all spatial points. The two time-compression prices are retained. -/
theorem eventually_carrierRealMean_source_bounds {μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    {G : ℝ≥0∞} (hG : G < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Space3) (F U : CylinderL2) (M N E₀ E₁ : ℝ),
      eLpNorm (cylinderWeightedMode 4 (fun l k => U (l,k))) 2 phaseFrequencyMeasure ≤ G →
      |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ M →
      ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤ N →
      |carrierRealMean n (fun _ => F - U) 0 x| ≤ E₀ →
      ‖carrierCutRealMeanGradient n (fun _ => F - U) (0,x)‖ ≤ E₁ →
      |carrierRealMean n (fun _ => F) 0 x| ≤ M + η * μ ^ 2 + E₀ ∧
        ‖carrierCutRealMeanGradient n (fun _ => F) (0,x)‖ ≤ N + η * μ ^ 2 + E₁ := by
  filter_upwards [eventually_carrierMeanProjection_tail_le hμ hη hG] with n hcut
  intro x F U M N E₀ E₁ hU hM hN hE₀ hE₁
  obtain ⟨hJ₀, hJ₁⟩ := hcut U x hU
  exact carrierRealMean_source_bounds_of_defects n x F U (hU.trans_lt hG)
    M N E₀ E₁ _ hM hN hE₀ hE₁ hJ₀ hJ₁

end QG.Scalar.Geometry.AuxiliaryPrice
