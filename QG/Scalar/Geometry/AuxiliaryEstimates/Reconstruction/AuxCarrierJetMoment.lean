import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Hölder applied to the adjacent derivative integral. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem ofReal_integral_eq_eLpNorm_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) = eLpNorm f 1 μ := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hn)]
  exact lintegral_congr fun x => by rw [← ofReal_norm, Real.norm_of_nonneg (hn x)]

private theorem carrierAdjacentHolder {p : ℝ} (hp : 2 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (ENNReal.ofReal (p / (p-2))) 1 := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < p/2),
    ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < p/(p-2)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have he : (p/2)⁻¹ + (p/(p-2))⁻¹ = 1 := by
    have hp' : p ≠ 0 := by linarith
    field_simp
    ring
  rw [he]
  simp

/-- Cancel the middle derivative's power after Hölder. The hypothesis is
the adjacent derivative estimate obtained by integration by parts.
The case of a zero middle derivative is included. -/
theorem lpNorm_adjacent_jet_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 2 < p) {a b : ℝ≥0∞}
    (hab : ENNReal.HolderTriple a b (ENNReal.ofReal (p/2)))
    {u v w : X → ℝ} (hu : MemLp u a μ) (hv : MemLp v (ENNReal.ofReal p) μ) (hw : MemLp w b μ)
    (h₀ : Integrable (fun x => ‖v x‖ ^ p) μ)
    (h₁ : Integrable (fun x => ‖u x‖ * ‖w x‖ * ‖v x‖ ^ (p-2)) μ)
    (h : (∫ x, ‖v x‖ ^ p ∂μ) ≤
      (p-1) * (∫ x, ‖u x‖ * ‖w x‖ * ‖v x‖ ^ (p-2) ∂μ)) :
    lpNorm v (ENNReal.ofReal p) μ ^ 2 ≤ (p-1) * lpNorm u a μ * lpNorm w b μ := by
  let _ := hab
  let _ := carrierAdjacentHolder hp
  have hp' : 0 < p := by linarith
  have hp₂ : 0 < p-2 := by linarith
  have hp₁ : 0 ≤ p-1 := by linarith
  have hprod : eLpNorm (fun x => ‖u x‖ * ‖w x‖) (ENNReal.ofReal (p/2)) μ ≤
      eLpNorm u a μ * eLpNorm w b μ := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := a) (q := b)
      (r := ENNReal.ofReal (p/2)) hu.aestronglyMeasurable.norm hw.aestronglyMeasurable.norm
    change eLpNorm (fun x => ‖u x‖ * ‖w x‖) _ _ ≤ _ at h
    rwa [eLpNorm_norm u hu.aestronglyMeasurable, eLpNorm_norm w hw.aestronglyMeasurable] at h
  have hpower :
      eLpNorm (fun x => ‖v x‖ ^ (p-2)) (ENNReal.ofReal (p/(p-2))) μ =
        eLpNorm v (ENNReal.ofReal p) μ ^ (p-2) := by
    rw [eLpNorm_norm_rpow v hv.aestronglyMeasurable hp₂, ← ENNReal.ofReal_mul (by positivity)]
    rw [div_mul_cancel₀ _ hp₂.ne']
  have hbound :
      eLpNorm (fun x => ‖u x‖ * ‖w x‖ * ‖v x‖ ^ (p-2)) 1 μ ≤
        (eLpNorm u a μ * eLpNorm w b μ) * eLpNorm v (ENNReal.ofReal p) μ ^ (p-2) := by
    have hm : AEStronglyMeasurable (fun x => ‖v x‖ ^ (p-2)) μ :=
      (Real.continuous_rpow_const hp₂.le).comp_aestronglyMeasurable hv.aestronglyMeasurable.norm
    exact (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (p/2))
      (q := ENNReal.ofReal (p/(p-2))) (r := 1)
      ((hu.aestronglyMeasurable.norm).mul hw.aestronglyMeasurable.norm) hm).trans
        (mul_le_mul' hprod hpower.le)
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hp₁, ofReal_integral_eq_eLpNorm_one h₀ (fun _ => by positivity),
    ofReal_integral_eq_eLpNorm_one h₁ (fun _ => by positivity),
    eLpNorm_norm_rpow v hv.aestronglyMeasurable hp', one_mul] at he
  have hs := he.trans (mul_le_mul' le_rfl hbound)
  have hf : ENNReal.ofReal (p-1) *
      ((eLpNorm u a μ * eLpNorm w b μ) * eLpNorm v (ENNReal.ofReal p) μ ^ (p-2)) ≠ ∞ := by
    have ht : eLpNorm v (ENNReal.ofReal p) μ ^ (p-2) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp₂.le hv.eLpNorm_ne_top
    finiteness
  have hs' := ENNReal.toReal_mono hf hs
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp₁,
    toReal_eLpNorm] at hs'
  let N := lpNorm v (ENNReal.ofReal p) μ
  change N ^ p ≤ (p-1) * (lpNorm u a μ * lpNorm w b μ * N ^ (p-2)) at hs'
  by_cases hN : N = 0
  · change N ^ 2 ≤ _
    rw [hN, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (mul_nonneg hp₁ lpNorm_nonneg) lpNorm_nonneg
  · have hNp : 0 < N := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hN)
    have heq : N ^ p = N^2 * N^(p-2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hNp]
      ring_nf
    rw [heq, show (p-1) * (lpNorm u a μ * lpNorm w b μ * N ^ (p-2)) =
      ((p-1) * lpNorm u a μ * lpNorm w b μ) * N ^ (p-2) by ring] at hs'
    exact le_of_mul_le_mul_right hs' (Real.rpow_pos_of_pos hNp _)


/-- A bounded physical L² jet belongs to every higher exponent, even on
the infinite spatial cylinder. -/
theorem carrier_memLp_of_bounded_two {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} {q : ℝ≥0∞}
    (hq : 2 ≤ q) (h₂ : MemLp f 2 μ) {B : ℝ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) : MemLp f q μ := by
  by_cases htop : q = ∞
  · subst q
    exact memLp_top_of_bound h₂.aestronglyMeasurable B h
  have hne : q ≠ 0 := ne_of_gt (zero_lt_two.trans_le hq)
  have hq' : (2 : ℝ) ≤ q.toReal := by
    simpa using ENNReal.toReal_mono htop hq
  refine (integrable_norm_rpow_iff h₂.aestronglyMeasurable hne htop).mp ?_
  have hi := h₂.integrable_norm_pow (p := 2) (by decide)
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ q.toReal) μ :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable h₂.aestronglyMeasurable.norm
  apply (hi.const_mul (B ^ (q.toReal-2))).mono' hm
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (by positivity),
    show ‖f x‖ ^ q.toReal = ‖f x‖ ^ (q.toReal-2) * ‖f x‖ ^ (2 : ℝ) from by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hq') (by norm_num)]
      congr 1
      ring, Real.rpow_two]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hq'))
    (sq_nonneg _)

/-- The absolute integrand in the integration-by-parts estimate is
integrable solely from its three assigned derivative exponents. -/
theorem integrable_adjacent_jet_rhs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 2 < p) {a b : ℝ≥0∞}
    (hab : ENNReal.HolderTriple a b (ENNReal.ofReal (p/2)))
    {u v w : X → ℝ} (hu : MemLp u a μ) (hv : MemLp v (ENNReal.ofReal p) μ) (hw : MemLp w b μ) :
    Integrable (fun x => ‖u x‖ * ‖w x‖ * ‖v x‖ ^ (p-2)) μ := by
  let _ := hab
  let _ := carrierAdjacentHolder hp
  have hp₂ : 0 < p-2 := by linarith
  have hv' : MemLp (fun x => ‖v x‖ ^ (p-2)) (ENNReal.ofReal (p/(p-2))) μ := by
    rw [memLp_iff, eLpNorm_norm_rpow v hv.aestronglyMeasurable hp₂, ← ENNReal.ofReal_mul (by positivity)]
    rw [div_mul_cancel₀ _ hp₂.ne']
    exact ENNReal.rpow_lt_top_of_nonneg hp₂.le hv.eLpNorm_ne_top
  exact memLp_one_iff_integrable.mp ((hu.norm.smul (r := ENNReal.ofReal (p/2)) hw.norm).smul (r := 1) hv')

end QG.Scalar.Geometry.AuxiliaryPrice
