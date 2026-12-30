import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A finite delay kernel transfers applied comparisons through the
spectral taper convolution, retaining the original spectator norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Evaporation.ClockDelayConvolution

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure X} [SFinite μ] {κ : Measure ℝ} [IsFiniteMeasure κ]

private theorem norm_integral_sq_le {d : ℝ → E} (hd : MemLp d 2 κ) :
    ‖∫ δ, d δ ∂κ‖ ^ 2 ≤ κ.real univ * ∫ δ, ‖d δ‖ ^ 2 ∂κ := by
  have hd' : MemLp d (ENNReal.ofReal 2) κ := by simpa using hd
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) κ := memLp_const 1
  have hCS : (∫ δ, ‖d δ‖ ∂κ) ≤ Real.sqrt (κ.real univ) * Real.sqrt (∫ δ, ‖d δ‖ ^ 2 ∂κ) := by
    simpa only [norm_one, one_mul, Real.one_rpow, Real.rpow_two, ← Real.sqrt_eq_rpow,
      integral_const, smul_eq_mul, one_pow, mul_one, norm_norm] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hOne hd'.norm
  calc
    _ ≤ (Real.sqrt (κ.real univ) * Real.sqrt (∫ δ, ‖d δ‖ ^ 2 ∂κ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans hCS) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt measureReal_nonneg,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- Averaging the delay difference on an arbitrary s-finite
spectator measure costs the total absolute kernel mass times the
kernel-weighted squared applied difference. -/
theorem integrated_delay_error (d : X × ℝ → E) (hd : MemLp d 2 (μ.prod κ)) :
    Integrable (fun x => ‖∫ δ, d (x,δ) ∂κ‖ ^ 2) μ ∧
      (∫ x, ‖∫ δ, d (x,δ) ∂κ‖ ^ 2 ∂μ) ≤
        κ.real univ * ∫ δ, (∫ x, ‖d (x,δ)‖ ^ 2 ∂μ) ∂κ := by
  have hD := hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hF := QG.Scalar.Records.RotorFubini.ae_memLp_fibreSection hd
  have hP : ∀ᵐ x ∂μ, ‖∫ δ, d (x,δ) ∂κ‖ ^ 2 ≤
      κ.real univ * ∫ δ, ‖d (x,δ)‖ ^ 2 ∂κ :=
    hF.mono fun _ h => norm_integral_sq_le h
  have hK : Integrable (fun x => κ.real univ * ∫ δ, ‖d (x,δ)‖ ^ 2 ∂κ) μ :=
    hD.integral_prod_left.const_mul _
  have hI : Integrable (fun x => ‖∫ δ, d (x,δ) ∂κ‖ ^ 2) μ := by
    refine hK.mono' (hd.aestronglyMeasurable.integral_prod_right'.norm.pow 2) ?_
    exact hP.mono fun x h => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h
  refine ⟨hI, (integral_mono_ae hI hK hP).trans_eq ?_⟩
  rw [integral_const_mul, ← integral_prod _ hD, integral_prod_symm _ hD]

/-- Apply the short-shift error on the original delay window and the
global bound on its complement. Each error pays the corresponding
mass of the same absolute kernel measure. -/
theorem integrated_split_delay_error (d : X × ℝ → E) (hd : MemLp d 2 (μ.prod κ))
    {S : Set ℝ} (hS : MeasurableSet S) {ε M : ℝ}
    (hNear : ∀ᵐ δ ∂κ.restrict S, (∫ x, ‖d (x,δ)‖ ^ 2 ∂μ) ≤ ε)
    (hFar : ∀ᵐ δ ∂κ.restrict Sᶜ, (∫ x, ‖d (x,δ)‖ ^ 2 ∂μ) ≤ M) :
    (∫ x, ‖∫ δ, d (x,δ) ∂κ‖ ^ 2 ∂μ) ≤
      κ.real univ * (κ.real S * ε + κ.real Sᶜ * M) := by
  have hD := hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hC : Integrable (fun δ => ∫ x, ‖d (x,δ)‖ ^ 2 ∂μ) κ := hD.integral_prod_right
  apply (integrated_delay_error d hd).2.trans
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  rw [← integral_add_compl hS hC]
  apply add_le_add
  · exact (integral_mono_ae hC.restrict (integrable_const _) hNear).trans_eq
      (by simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul])
  · exact (integral_mono_ae hC.restrict (integrable_const _) hFar).trans_eq
      (by simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul])

/-- Absolute delay measure of the actual convolution kernel. -/
def delayMeasure (K : ℝ → ℂ) : Measure ℝ := volume.withDensity (fun δ => ‖K δ‖ₑ)

/-- Incorporate the scalar kernel as its phase on the absolute kernel
measure. This identity includes the zero set of the kernel. -/
theorem delay_integral_eq [CompleteSpace E] (K : ℝ → ℂ) (hK : Measurable K) (d : ℝ → E) :
    (∫ δ, ((‖K δ‖ : ℂ)⁻¹ * K δ) • d δ ∂delayMeasure K) =
      ∫ δ, K δ • d δ := by
  rw [delayMeasure]
  simp_rw [enorm_eq_nnnorm]
  rw [integral_withDensity_eq_integral_smul hK.nnnorm]
  apply integral_congr_ae
  filter_upwards with δ
  by_cases h0 : K δ = 0
  · simp [h0]
  · change ‖K δ‖ • (((‖K δ‖ : ℂ)⁻¹ * K δ) • d δ) = K δ • d δ
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← mul_assoc]
    let a : ℂ := (‖K δ‖ : ℝ)
    change (a * a⁻¹ * K δ) • d δ = K δ • d δ
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    rw [mul_inv_cancel₀ ha, one_mul]

theorem delayMeasure_mass (K : ℝ → ℂ) (hK : Measurable K) {S : Set ℝ} (hS : MeasurableSet S) :
    (delayMeasure K).real S = ∫ δ in S, ‖K δ‖ := by
  rw [measureReal_def, delayMeasure, withDensity_apply _ hS]
  refine (congrArg ENNReal.toReal ?_).trans
    (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict S)
      (ae_of_all _ fun δ => norm_nonneg (K δ)) hK.norm.aestronglyMeasurable.restrict).symm
  exact lintegral_congr fun δ => (ofReal_norm (K δ)).symm

theorem delayMeasure_finite (K : ℝ → ℂ) (hK : Integrable K) : IsFiniteMeasure (delayMeasure K) := by
  refine ⟨?_⟩
  rw [delayMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hK.hasFiniteIntegral


/-- A complex delay kernel transfers the two applied squared errors to
the squared norm of the convolution difference, on the original
spectator measure. -/
theorem integrated_kernel_error [CompleteSpace E] (K : ℝ → ℂ) (hK : Integrable K) (hmK : Measurable K)
    (d : X × ℝ → E) (hd : MemLp d 2 (μ.prod (delayMeasure K)))
    {S : Set ℝ} (hS : MeasurableSet S) {ε M : ℝ}
    (hNear : ∀ᵐ δ ∂volume.restrict S, (∫ x, ‖d (x,δ)‖ ^ 2 ∂μ) ≤ ε)
    (hFar : ∀ᵐ δ ∂volume.restrict Sᶜ, (∫ x, ‖d (x,δ)‖ ^ 2 ∂μ) ≤ M) :
    (∫ x, ‖∫ δ, K δ • d (x,δ)‖ ^ 2 ∂μ) ≤
      (∫ δ, ‖K δ‖) * ((∫ δ in S, ‖K δ‖) * ε + (∫ δ in Sᶜ, ‖K δ‖) * M) := by
  let κ := delayMeasure K
  let : IsFiniteMeasure κ := delayMeasure_finite K hK
  let phase (δ : ℝ) : ℂ := ((‖K δ‖ : ℂ)⁻¹ * K δ)
  let D (q : X × ℝ) := phase q.2 • d q
  have hPhase : Measurable phase :=
    (Complex.continuous_ofReal.measurable.comp hmK.norm).inv.mul hmK
  have hD (q : X × ℝ) : ‖D q‖ ≤ ‖d q‖ := by
    change ‖phase q.2 • d q‖ ≤ ‖d q‖
    rw [norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold phase
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h : ‖K q.2‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hLp : MemLp D 2 (μ.prod κ) := hd.mono
    ((hPhase.comp measurable_snd).aestronglyMeasurable.smul hd.aestronglyMeasurable)
    (ae_of_all _ hD)
  have hAC : κ ≪ volume := withDensity_absolutelyContinuous _ _
  have hCompare : ∀ᵐ δ ∂κ, (∫ x, ‖D (x,δ)‖ ^ 2 ∂μ) ≤ ∫ x, ‖d (x,δ)‖ ^ 2 ∂μ := by
    have hA := (hLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_left_ae
    have hB := (hd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_left_ae
    filter_upwards [hA, hB] with δ hAδ hBδ
    exact integral_mono hAδ hBδ fun x => pow_le_pow_left₀ (norm_nonneg _) (hD (x,δ)) 2
  have hN : ∀ᵐ δ ∂κ.restrict S, (∫ x, ‖D (x,δ)‖ ^ 2 ∂μ) ≤ ε :=
    ((ae_restrict_of_ae hCompare).and ((hAC.restrict S).ae_le hNear)).mono
      (fun _ h => h.1.trans h.2)
  have hF : ∀ᵐ δ ∂κ.restrict Sᶜ, (∫ x, ‖D (x,δ)‖ ^ 2 ∂μ) ≤ M :=
    ((ae_restrict_of_ae hCompare).and ((hAC.restrict Sᶜ).ae_le hFar)).mono
      (fun _ h => h.1.trans h.2)
  have h := integrated_split_delay_error D hLp hS hN hF
  have hEq (x : X) : (∫ δ, D (x,δ) ∂κ) = ∫ δ, K δ • d (x,δ) :=
    delay_integral_eq K hmK (fun δ => d (x,δ))
  simp_rw [hEq] at h
  simpa only [κ, delayMeasure_mass K hmK hS, delayMeasure_mass K hmK hS.compl,
    delayMeasure_mass K hmK MeasurableSet.univ, setIntegral_univ] using h

end QG.Scalar.Evaporation.ClockDelayConvolution
