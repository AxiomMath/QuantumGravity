import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The angular-valued Fourier transform on a fixed compact interval. -/

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def enclosurePhase (x : ℝ) : ℂ := -Complex.I * (x : ℂ)

/-- The unitary angular-frequency convention, with negative exponential. -/
def areaEnclosureCompactFourier (a b : ℝ) (q : ℝ → E) (z : ℂ) : E :=
  (Real.sqrt (2 * Real.pi))⁻¹ •
    ∫ x in Icc a b, Complex.exp (enclosurePhase x * z) • q x

private theorem enclosurePhase_norm (x : ℝ) : ‖enclosurePhase x‖ = |x| := by
  simp [enclosurePhase, Complex.norm_real, Real.norm_eq_abs]

private theorem enclosurePhase_mul_re (x : ℝ) (z : ℂ) :
    (enclosurePhase x * z).re = x * z.im := by
  simp [enclosurePhase, Complex.mul_re, Complex.mul_im]

private theorem enclosureCoordinate_abs_le {D a b x : ℝ}
    (ha : -D ≤ a) (hb : b ≤ D) (hx : x ∈ Icc a b) : |x| ≤ D :=
  abs_le.mpr ⟨ha.trans hx.1, hx.2.trans hb⟩

private theorem enclosureKernel_bound {D x : ℝ} (hx : |x| ≤ D) (z : ℂ) :
    ‖Complex.exp (enclosurePhase x * z)‖ ≤ Real.exp (D * |z.im|) := by
  rw [Complex.norm_exp, enclosurePhase_mul_re]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)))

omit [CompleteSpace E] in
/-- Holomorphic extension for integrable angular profiles on a fixed compact
offset interval. The proof controls a full complex neighborhood at each point. -/
theorem areaEnclosureCompactFourier_differentiable {a b : ℝ} {q : ℝ → E}
    (hq : IntegrableOn q (Icc a b)) :
    Differentiable ℂ (areaEnclosureCompactFourier a b q) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let D := max |a| |b|
  have hD : 0 ≤ D := (abs_nonneg a).trans (le_max_left _ _)
  have hxa : -D ≤ a := by
    have h := (neg_le_abs a).trans (le_max_left |a| |b|)
    linarith
  have hxb : b ≤ D := (le_abs_self b).trans (le_max_right _ _)
  have hs : ∀ᵐ x ∂μ, x ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  let K := fun (z : ℂ) (x : ℝ) => Complex.exp (enclosurePhase x * z) • q x
  let K' := fun (z : ℂ) (x : ℝ) =>
    (Complex.exp (enclosurePhase x * z) * enclosurePhase x) • q x
  have hKm (z : ℂ) : AEStronglyMeasurable (K z) μ := by
    apply AEStronglyMeasurable.smul _ hq.aestronglyMeasurable
    exact (by unfold enclosurePhase; fun_prop : Continuous
      (fun x : ℝ => Complex.exp (enclosurePhase x * z))).aestronglyMeasurable
  have hK'm (z : ℂ) : AEStronglyMeasurable (K' z) μ := by
    apply AEStronglyMeasurable.smul _ hq.aestronglyMeasurable
    exact (by unfold enclosurePhase; fun_prop : Continuous
      (fun x : ℝ => Complex.exp (enclosurePhase x * z) * enclosurePhase x)).aestronglyMeasurable
  intro z
  have hKi : Integrable (K z) μ := by
    apply (hq.norm.const_mul (Real.exp (D * |z.im|))).mono' (hKm z)
    filter_upwards [hs] with x hx
    exact norm_smul _ _ |>.le.trans
      (mul_le_mul_of_nonneg_right (enclosureKernel_bound (enclosureCoordinate_abs_le hxa hxb hx) z)
        (norm_nonneg _))
  have hBound : ∀ᵐ x ∂μ, ∀ w ∈ ball z 1,
      ‖K' w x‖ ≤ Real.exp (D * (‖z‖ + 1)) * D * ‖q x‖ := by
    filter_upwards [hs] with x hx w hw
    have hxD := enclosureCoordinate_abs_le hxa hxb hx
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have hw₁ : ‖w - z‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hw
      have ht := norm_add_le (w-z) z
      rw [sub_add_cancel] at ht
      linarith only [ht, hw₁]
    have hKw :=
      (enclosureKernel_bound hxD w).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm w).trans hw') hD))
    rw [show K' w x = (Complex.exp (enclosurePhase x * w) * enclosurePhase x) • q x from rfl,
      norm_smul, norm_mul, enclosurePhase_norm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hKw hxD (abs_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _)
  have hDiff : ∀ᵐ x ∂μ, ∀ w ∈ ball z 1, HasDerivAt (K · x) (K' w x) w := by
    refine ae_of_all _ fun x w _ => ?_
    simpa only [K, K', id_eq, mul_one] using
      (((hasDerivAt_id w).const_mul (enclosurePhase x)).cexp.smul_const (q x))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z zero_lt_one) (Eventually.of_forall hKm) hKi (hK'm z)
    hBound (hq.norm.const_mul (Real.exp (D * (‖z‖ + 1)) * D)) hDiff).2
  exact ((h.const_smul (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)).differentiableAt)

omit [CompleteSpace E] in
/-- The exponential bound uses the actual integral of the profile norm
on the offset interval and the largest absolute offset. -/
theorem areaEnclosureCompactFourier_norm_le {D a b : ℝ} {q : ℝ → E}
    (ha : -D ≤ a) (hb : b ≤ D) (hq : IntegrableOn q (Icc a b)) (z : ℂ) :
    ‖areaEnclosureCompactFourier a b q z‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (D * |z.im|) * ∫ x in Icc a b, ‖q x‖) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have hm : AEStronglyMeasurable (fun x => Complex.exp (enclosurePhase x * z) • q x) μ :=
    (by unfold enclosurePhase; fun_prop : Continuous
      (fun x : ℝ => Complex.exp (enclosurePhase x * z))).aestronglyMeasurable.smul
        hq.aestronglyMeasurable
  have hB : ∀ᵐ x ∂μ, ‖Complex.exp (enclosurePhase x * z) • q x‖ ≤
      Real.exp (D * |z.im|) * ‖q x‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (enclosureKernel_bound (enclosureCoordinate_abs_le ha hb hx) z)
      (norm_nonneg _)
  rw [areaEnclosureCompactFourier, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae ((hq.norm.const_mul _).mono' hm hB).norm (hq.norm.const_mul _) hB)

omit [CompleteSpace E] [NormedSpace ℂ E] in
/-- Cauchy–Schwarz on the offset interval for an angular-valued L² profile. -/
theorem areaEnclosureCompactProfile_L1_le_L2 {a b : ℝ} (hab : a ≤ b)
    {q : ℝ → E} (hq : MemLp q 2 (volume.restrict (Icc a b))) :
    (∫ x in Icc a b, ‖q x‖) ≤
      Real.sqrt (b-a) * Real.sqrt (∫ x in Icc a b, ‖q x‖^2) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ :=
    memLp_const 1
  have hTwo : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hTwo
    (ae_of_all _ fun _ : ℝ => zero_le_one) (ae_of_all _ fun x : ℝ => norm_nonneg (q x))
    (by simpa using hOne) (by simpa using hq.norm)
  have hMass : (∫ _ : ℝ, (1 : ℝ) ∂μ) = b-a := by
    simp [μ, hab]
  simp only [one_mul, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow, hMass] at h
  exact h

omit [CompleteSpace E] in
/-- The pointwise L² estimate with the unitary Fourier normalization and
the fixed interval width. -/
theorem areaEnclosureCompactFourier_L2_bound {D a b : ℝ} {q : ℝ → E}
    (hab : a ≤ b) (ha : -D ≤ a) (hb : b ≤ D)
    (hq : MemLp q 2 (volume.restrict (Icc a b))) (z : ℂ) :
    ‖areaEnclosureCompactFourier a b q z‖ ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (b-a)) *
        Real.sqrt (∫ x in Icc a b, ‖q x‖^2) * Real.exp (D * |z.im|) := by
  have h := areaEnclosureCompactFourier_norm_le ha hb (hq.integrable (by norm_num)) z
  calc
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (D * |z.im|) *
        (Real.sqrt (b-a) * Real.sqrt (∫ x in Icc a b, ‖q x‖^2))) := h.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (areaEnclosureCompactProfile_L1_le_L2 hab hq)
          (Real.exp_nonneg _)) (by positivity))
    _ = _ := by ring

/-- With pointwise conjugation on the complex angular space, negative real
frequency is exactly the conjugate of the positive frequency for the
conjugate profile. The real Fourier normalization is preserved. -/
theorem areaEnclosureCompactFourier_reflect {a b : ℝ} (q : ℝ → E)
    (J : E →ₗᵢ[ℝ] E) (hJ : ∀ c : ℂ, ∀ y, J (c • y) = (star c) • J y) (p : ℝ) :
    areaEnclosureCompactFourier a b (fun x => J (q x)) p =
      J (areaEnclosureCompactFourier a b q (-p : ℝ)) := by
  unfold areaEnclosureCompactFourier
  rw [map_smul, ← J.integral_comp_comm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Complex.exp (enclosurePhase x * (p : ℂ)) • J (q x) =
    J (Complex.exp (enclosurePhase x * ((-p : ℝ) : ℂ)) • q x)
  rw [hJ]
  change _ = (starRingEnd ℂ) (Complex.exp (enclosurePhase x * ((-p : ℝ) : ℂ))) • J (q x)
  rw [← Complex.exp_conj]
  congr 2
  simp [enclosurePhase]

end QG.Scalar.Laboratory
