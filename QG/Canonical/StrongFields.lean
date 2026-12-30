import QG.Canonical.FirstOrder
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Regularity and symmetry of the inverse Fourier representatives of strong energy data. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Canonical.Energy
open QG.ScalarModel

private def momentumDecay (k : Space3) : ℝ := (1 + ‖k‖ ^ 2)⁻¹

private theorem momentumDecay_memLp : MemLp momentumDecay 2 volume := by
  have hm : Measurable momentumDecay := by unfold momentumDecay; fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have h := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3])
  refine h.congr (Eventually.of_forall fun k => ?_)
  simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖ ^ 2), Real.rpow_two, momentumDecay, inv_pow]

private def localInvNorm (k : Space3) : ℝ := if ‖k‖ < 1 then ‖k‖⁻¹ else 0

private theorem localInvNorm_memLp : MemLp localInvNorm 2 volume := by
  have hm : Measurable localInvNorm :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_norm.inv
      measurable_const
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hball : IntegrableOn (fun k : Space3 => (‖k‖⁻¹)^2) (Metric.ball 0 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by norm_num [Space3])
      (by norm_num [Space3]) _ (by fun_prop)
    exact Eventually.of_forall fun k => by
      simp [Real.rpow_neg (norm_nonneg k), inv_pow]
  have heq : (fun k => localInvNorm k ^ 2) =
      (Metric.ball (0 : Space3) 1).indicator (fun k => (‖k‖⁻¹)^2) := by
    funext k
    by_cases hk : ‖k‖ < 1 <;> simp [localInvNorm, Set.indicator, Metric.mem_ball, dist_zero_right, hk]
  rw [heq]
  exact hball.integrable_indicator measurableSet_ball

private theorem position_multiplier_memLp :
    MemLp (fun k : Space3 => ‖((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ)⁻¹‖ * momentumDecay k) 2 volume := by
  refine (momentumDecay_memLp.add localInvNorm_memLp).mono (by unfold momentumDecay; fun_prop)
    (Eventually.of_forall fun k => ?_)
  have hd : 0 < momentumDecay k := by unfold momentumDecay; positivity
  have hd₁ : momentumDecay k ≤ 1 := by
    unfold momentumDecay
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg ‖k‖))
  have hs : 1 ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
  have hn : 0 ≤ ‖k‖⁻¹ := inv_nonneg.mpr (norm_nonneg k)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hd.le), norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg k)), mul_inv_rev,
    Pi.add_apply, Real.norm_of_nonneg (add_nonneg hd.le (by unfold localInvNorm; split <;> positivity))]
  calc
    ‖k‖⁻¹ * (Real.sqrt 2)⁻¹ * momentumDecay k ≤ ‖k‖⁻¹ * momentumDecay k :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn (inv_le_one_of_one_le₀ hs)) hd.le
    _ ≤ momentumDecay k + localInvNorm k := by
      by_cases hk : ‖k‖ < 1
      · rw [localInvNorm, ite_eq_left hk]
        exact (mul_le_of_le_one_right hn hd₁).trans (le_add_of_nonneg_left hd.le)
      · rw [localInvNorm, ite_eq_right hk, add_zero]
        exact mul_le_of_le_one_left hd.le (inv_le_one_of_one_le₀ (le_of_not_gt hk))

private theorem weighted_components {y : Amp} (hy : SmoothEnergy y) (m : ℕ) (j : Component) :
    MemLp (fun k => bracket k ^ m • y k j) 2 volume ∧
      MemLp (fun k => bracket k ^ m • realMate y k j) 2 volume := by
  have h : MemLp (fun k => bracket k ^ m • y k j) 2 volume := (hy m).1 j
  have hneg : MeasurePreserving (fun k : Space3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  refine ⟨h, ?_⟩
  have heq : star ((fun k => bracket k ^ m • y k j) ∘ fun k => -k) =ᵐ[volume]
      fun k => bracket k ^ m • realMate y k j :=
    Eventually.of_forall fun k => by simp [Function.comp_def, realMate, bracket, Complex.real_smul]
  exact (memLp_congr_ae heq).1 ((h.comp_measurePreserving hneg).star)

private theorem inverseReal_contDiff {f : Space3 → ℂ} {N : ℕ∞}
    (hf : ∀ m : ℕ, m ≤ N → Integrable (fun k => ‖k‖ ^ m * ‖f k‖)) :
    ContDiff ℝ N (inverseReal f) := by
  have hF : ContDiff ℝ N (𝓕 f) := Real.contDiff_fourier hf
  have ha : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hform : inverseReal f =
      fun x => (2 * Real.pi) ^ (-3 / 2 : ℝ) * (𝓕 f (-((2 * Real.pi)⁻¹ • x))).re := by
    funext x
    have h : (∫ k, cis ⟪k, x⟫_ℝ * f k) = 𝓕 f (-((2 * Real.pi)⁻¹ • x)) := by
      rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq']
      exact integral_congr_ae (Eventually.of_forall fun k => by
        change cis ⟪k, x⟫_ℝ * f k =
          Complex.exp (↑(2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ) * Complex.I) • f k
        rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        simp [cis, smul_eq_mul, mul_comm Complex.I])
    simp only [inverseReal, h]
  have hs : ContDiff ℝ N (fun x : Space3 => -((2 * Real.pi)⁻¹ • x)) :=
    ((contDiff_id (E := Space3)).const_smul ((2 * Real.pi)⁻¹)).neg
  rw [hform]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hF.comp hs))

private theorem inverseReal_weighted_contDiff {f w : Space3 → ℂ} {N : ℕ∞}
    (hf : ∀ m : ℕ, MemLp (fun k => bracket k ^ m • f k) 2 volume) (hw : Measurable w)
    (hLp : MemLp (fun k => ‖w k‖ * momentumDecay k) 2 volume) :
    ContDiff ℝ N (inverseReal (fun k => w k * f k)) := by
  apply inverseReal_contDiff
  intro m _
  have hm : AEStronglyMeasurable f volume := by
    simpa only [pow_zero, one_smul] using (hf 0).aestronglyMeasurable
  have hmajor := memLp_one_iff_integrable.mp (hLp.fun_mul (r := 1) (hf (m + 2)).norm)
  refine hmajor.mono' ((measurable_norm.pow_const m).aestronglyMeasurable.mul
    (hw.aestronglyMeasurable.mul hm).norm) (Eventually.of_forall fun k => ?_)
  have hb : ‖k‖ ≤ bracket k :=
    (Real.le_sqrt (norm_nonneg k) (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have hs : momentumDecay k * bracket k ^ (m + 2) = bracket k ^ m := by
    have hsq : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [pow_add, hsq, momentumDecay, mul_comm (bracket k ^ m), ← mul_assoc,
      inv_mul_cancel₀ (by positivity : 1 + ‖k‖ ^ 2 ≠ 0), one_mul]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg k) _) (norm_nonneg _)),
    norm_mul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _) (m + 2))]
  calc
    ‖k‖ ^ m * (‖w k‖ * ‖f k‖) ≤ bracket k ^ m * (‖w k‖ * ‖f k‖) := by gcongr
    _ = ‖w k‖ * momentumDecay k * (bracket k ^ (m + 2) * ‖f k‖) := by
      rw [← hs]
      ring

theorem position_smooth {y : Amp} (hy : SmoothEnergy y) (j : Component) :
    ContDiff ℝ 2 (position y j) := by
  have heq : position y j = inverseReal (fun k =>
      ((Real.sqrt 2 * ‖k‖ : ℝ) : ℂ)⁻¹ * (y k j + realMate y k j)) := by
    unfold position
    congr 1
    funext k
    rw [div_eq_mul_inv, mul_comm]
  rw [heq]
  apply inverseReal_weighted_contDiff _ (by fun_prop) position_multiplier_memLp
  intro m
  obtain ⟨h, hmate⟩ := weighted_components hy m j
  simp_rw [smul_add]
  exact h.add hmate

theorem velocity_smooth {y : Amp} (hy : SmoothEnergy y) (j : Component) :
    ContDiff ℝ 1 (velocity y j) := by
  simp only [velocity, ← div_mul_eq_mul_div]
  apply inverseReal_weighted_contDiff _ measurable_const
    (momentumDecay_memLp.const_mul ‖-Complex.I / Real.sqrt 2‖)
  intro m
  obtain ⟨h, hmate⟩ := weighted_components hy m j
  simp_rw [smul_sub]
  exact h.sub hmate

private theorem inverseReal_ae_congr {f g : Space3 → ℂ} (h : f =ᵐ[volume] g) :
    inverseReal f = inverseReal g := by
  funext x
  unfold inverseReal
  rw [integral_congr_ae (h.mono fun k hk => congrArg (fun z => cis ⟪k, x⟫_ℝ * z) hk)]

theorem tensor_fields_symm {y : Amp} (hy : SmoothEnergy y) (i j : Axis) :
    position y (tt i j) = position y (tt j i) ∧ velocity y (tt i j) = velocity y (tt j i) := by
  have h0 := hy 0
  change Amplitude (fun k => bracket k ^ (0 : ℕ) • y k) at h0
  have h : Amplitude y := by simpa only [pow_zero, one_smul] using h0
  have hneg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h.2
  constructor
  · apply inverseReal_ae_congr
    filter_upwards [h.2, hneg] with k hk hkn
    simp only [realMate, hk.1 i j, hkn.1 i j]
  · apply inverseReal_ae_congr
    filter_upwards [h.2, hneg] with k hk hkn
    simp only [realMate, hk.1 i j, hkn.1 i j]

end QG.Canonical.Energy
