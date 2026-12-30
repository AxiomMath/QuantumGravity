import QG.Scalar.Geometry.Dirichlet.PerturbSobolev
import Mathlib.MeasureTheory.Function.Holder

/-! Hölder estimates for mixed spatial forms on compact auxiliary tests. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel

set_option synthInstance.maxSize 1024

/-- Hölder's inequality for real-valued spatial products in real norm form. -/
theorem spatial_lpNorm_mul {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f g : Function3} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    lpNorm (f*g) r volume ≤ lpNorm f p volume * lpNorm g q volume := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  change eLpNorm (f*g) r volume ≤ _ at h
  have ht := ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  simpa only [ENNReal.toReal_mul, toReal_eLpNorm] using ENNReal.toReal_mono ht h

private theorem spatial_abs_integral_le_l1 {f : Function3} (hf : MemLp f 1 volume) :
    |∫ x, f x| ≤ lpNorm f 1 volume := by
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm f

theorem spatial_holder_pair {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1]
    {f g : Function3} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    Integrable (f*g) ∧ |∫ x, (f*g) x| ≤ lpNorm f p volume * lpNorm g q volume :=
  ⟨memLp_one_iff_integrable.mp (hf.mul hg),
    (spatial_abs_integral_le_l1 (hf.mul hg)).trans (spatial_lpNorm_mul hf hg)⟩

theorem spatial_holder_grad_grad {f g h : Function3}
    (hf : MemLp f ∞ volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    Integrable (f*g*h) ∧
      |∫ x, (f*g*h) x| ≤ lpNorm f ∞ volume * lpNorm g 2 volume * lpNorm h 2 volume := by
  refine ⟨(spatial_holder_pair (hf.mul hg : MemLp (f*g) 2 volume) hh).1, ?_⟩
  exact (spatial_holder_pair (hf.mul hg : MemLp (f*g) 2 volume) hh).2.trans
    (mul_le_mul_of_nonneg_right (spatial_lpNorm_mul hf hg) lpNorm_nonneg)

private theorem holder_nnreal (p q r : ℝ≥0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : (p : ℝ)⁻¹ + (q : ℝ)⁻¹ = (r : ℝ)⁻¹) :
    ENNReal.HolderTriple (p : ℝ≥0∞) (q : ℝ≥0∞) (r : ℝ≥0∞) := by
  constructor
  rw [← ENNReal.coe_inv hp, ← ENNReal.coe_inv hq, ← ENNReal.coe_inv hr, ← ENNReal.coe_add,
    ENNReal.coe_inj]
  exact_mod_cast h

private theorem holder_three_six : ENNReal.HolderTriple 3 6 2 := by
  exact_mod_cast holder_nnreal 3 6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem holder_six_six : ENNReal.HolderTriple 6 6 3 := by
  exact_mod_cast holder_nnreal 6 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem holder_three_halves_three : ENNReal.HolderTriple (3/2) 3 1 := by
  simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_one] using
    holder_nnreal (3/2) 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem holder_three_three : ENNReal.HolderTriple 3 3 (3/2) := by
  simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using
    holder_nnreal 3 3 (3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem spatial_holder_val_grad {f g h : Function3}
    (hf : MemLp f 3 volume) (hg : MemLp g 6 volume) (hh : MemLp h 2 volume) :
    Integrable (f*g*h) ∧
      |∫ x, (f*g*h) x| ≤ lpNorm f 3 volume * lpNorm g 6 volume * lpNorm h 2 volume := by
  let _ := holder_three_six
  refine ⟨(spatial_holder_pair (hf.mul hg : MemLp (f*g) 2 volume) hh).1, ?_⟩
  exact (spatial_holder_pair (hf.mul hg : MemLp (f*g) 2 volume) hh).2.trans
    (mul_le_mul_of_nonneg_right (spatial_lpNorm_mul hf hg) lpNorm_nonneg)

theorem spatial_holder_val_val {f g h : Function3}
    (hf : MemLp f (3/2) volume) (hg : MemLp g 6 volume) (hh : MemLp h 6 volume) :
    Integrable (f*g*h) ∧
      |∫ x, (f*g*h) x| ≤ lpNorm f (3/2) volume * lpNorm g 6 volume * lpNorm h 6 volume := by
  let _ := holder_six_six
  let _ := holder_three_halves_three
  have hp := spatial_holder_pair hf (hg.mul hh : MemLp (g*h) 3 volume)
  rw [← mul_assoc] at hp
  exact ⟨hp.1, hp.2.trans ((mul_le_mul_of_nonneg_left (spatial_lpNorm_mul hg hh) lpNorm_nonneg).trans_eq
    (by ring))⟩

theorem spatial_holder_val_val_two_coefficients {f g u v : Function3}
    (hf : MemLp f 3 volume) (hg : MemLp g 3 volume)
    (hu : MemLp u 6 volume) (hv : MemLp v 6 volume) :
    Integrable (f*g*u*v) ∧
      |∫ x, (f*g*u*v) x| ≤ lpNorm f 3 volume * lpNorm g 3 volume *
        lpNorm u 6 volume * lpNorm v 6 volume := by
  let _ := holder_three_three
  have h := spatial_holder_val_val (hf.mul hg : MemLp (f*g) (3/2) volume) hu hv
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (spatial_lpNorm_mul hf hg) lpNorm_nonneg) lpNorm_nonneg)⟩

end QG.Scalar.Geometry
