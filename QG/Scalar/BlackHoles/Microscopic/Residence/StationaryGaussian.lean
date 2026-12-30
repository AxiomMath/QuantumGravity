import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLists
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

/-! Gaussian tilting for the stationary cavity allocation. All integrals
use Lebesgue measure on the full real line or its positive restriction. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic

/-- Gaussian weight in the residual multiplicities after the energy tilt. -/
def cavityGaussian (rate E u : ℝ) : ℝ :=
  Real.exp (u * E - u ^ 2 / (4 * rate)) / Real.sqrt (4 * Real.pi * rate)

private theorem cavityGaussian_eq {rate : ℝ} (hrate : 0 < rate) (E u : ℝ) :
    cavityGaussian rate E u =
      (Real.exp (rate * E ^ 2) / Real.sqrt (4 * Real.pi * rate)) *
        Real.exp (-(1 / (4 * rate)) * (u - 2 * rate * E) ^ 2) := by
  unfold cavityGaussian
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem cavityGaussian_integrable {rate : ℝ} (hrate : 0 < rate) (E : ℝ) :
    Integrable (cavityGaussian rate E) := by
  rw [funext (cavityGaussian_eq hrate E)]
  have hg := integrable_exp_neg_mul_sq (b := 1 / (4 * rate)) (by positivity)
  have hg' := hg.comp_sub_right (2 * rate * E)
  exact hg'.const_mul _

theorem cavityGaussian_integral {rate : ℝ} (hrate : 0 < rate) (E : ℝ) :
    ∫ u, cavityGaussian rate E u = Real.exp (rate * E ^ 2) := by
  simp_rw [cavityGaussian_eq hrate]
  rw [integral_const_mul]
  have he : (∫ u : ℝ, Real.exp (-(1 / (4 * rate)) * (u - 2 * rate * E) ^ 2)) =
      ∫ u : ℝ, Real.exp (-(1 / (4 * rate)) * u ^ 2) :=
    integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(1 / (4 * rate)) * u ^ 2)) _
  rw [he, integral_gaussian]
  have h : Real.pi / (1 / (4 * rate)) = 4 * Real.pi * rate := by
    field_simp
  rw [h, div_mul_cancel₀ _ (by positivity)]

/-- The product in the residual count, using the actual bin frequencies. -/
def cavityFactor (s : IdleLaw.Setting) (I : Finset Bin) (u : ℝ) : ℝ :=
  ∏ i ∈ I, (1 - Real.exp (-u * IdleLaw.mass s i.2))

theorem cavityFactor_nonneg {s : IdleLaw.Setting} (hs : 0 ≤ spacing s)
    (I : Finset Bin) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ cavityFactor s I u := by
  refine Finset.prod_nonneg fun i _ => sub_nonneg.mpr ?_
  apply Real.exp_le_one_iff.mpr
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hu (mul_nonneg (Nat.cast_nonneg _) hs))

theorem cavityFactor_le_one {s : IdleLaw.Setting} (hs : 0 ≤ spacing s)
    (I : Finset Bin) {u : ℝ} (hu : 0 ≤ u) :
    cavityFactor s I u ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro i _
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hu (mul_nonneg (Nat.cast_nonneg _) hs))
  · intro i _
    exact sub_le_self _ (Real.exp_nonneg _)

theorem cavityResidual_integrable {s : IdleLaw.Setting} (d : Mesh s)
    (hs : 0 ≤ spacing s) (I : Finset Bin) (l : ℕ) :
    IntegrableOn (fun u => cavityGaussian d.rate (IdleLaw.mass s l) u * cavityFactor s I u) (Ioi 0) := by
  have hrate := d.allowed.2.2.2.2.1.1
  refine (cavityGaussian_integrable hrate (IdleLaw.mass s l)).integrableOn.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold cavityGaussian cavityFactor
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hG : 0 ≤ cavityGaussian d.rate (IdleLaw.mass s l) u := by unfold cavityGaussian; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hG (cavityFactor_nonneg hs I hu.le))]
    exact mul_le_of_le_one_right hG (cavityFactor_le_one hs I hu.le)

theorem residual_eq_floor {s : IdleLaw.Setting} (d : Mesh s) (I : Finset Bin) (l : ℕ) :
    residual d I l =
      ⌊∫ u in Set.Ioi 0, cavityGaussian d.rate (IdleLaw.mass s l) u * cavityFactor s I u⌋₊ := rfl

end QG.Scalar.Microscopic
