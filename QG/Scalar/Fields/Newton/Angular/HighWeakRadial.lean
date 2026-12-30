import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrementBounds
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
import Mathlib.Analysis.Calculus.MeanValue

/-! Radial weak norm bounds from the Hessian of a degree-six Taylor sequence. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory

open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

private abbrev E := ↥freeSpace

/-- On a radial segment, a weak Hessian bound controls the value and each
tested gradient of a mass whose increments start in degree six. -/
theorem high_weak_radial {f : ℕ → ↥freeSpace → ℝ} (h : NewtonIncrements 6 f)
    (n : ℕ) (x : ↥freeSpace) {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v w : ↥freeSpace,
      |fderiv ℝ (fderiv ℝ (f n)) (u • x) v w| ≤ C * weakNorm v * weakNorm w) :
    |f n x| ≤ C * weakNorm x ^ 2 ∧
      ∀ v : ↥freeSpace, |fderiv ℝ (f n) x v| ≤ C * weakNorm x * weakNorm v := by
  have hValueZero : f n 0 = 0 := by
    rw [← newton_increment_sum f n 0]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨p, hp⟩ := h j
    rw [hp]
    exact p.map_coord_zero ⟨0, by omega⟩ rfl
  have hGradZero (v : E) : fderiv ℝ (f n) 0 v = 0 := by
    let A : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap
    change A (fderiv ℝ (f n) 0) = 0
    rw [← newton_increment_sum (fun k z => A (fderiv ℝ (f k) z)) n 0]
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨p, hp⟩ := h.lift (d := 5) A j
    rw [hp]
    exact p.map_coord_zero ⟨0, by omega⟩ rfl
  have hLine (u : ℝ) : HasDerivAt (fun s : ℝ => s • x) x u := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id u).smul_const x
  have hZero : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hOne : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hGrad (u : ℝ) (hu : u ∈ Icc 0 1) (v : E) :
      |fderiv ℝ (f n) (u • x) v| ≤ C * weakNorm x * weakNorm v := by
    have hDer (s : ℝ) :
        HasDerivAt (fun q : ℝ => fderiv ℝ (f n) (q • x) v)
          (fderiv ℝ (fderiv ℝ (f n)) (s • x) x v) s := by
      have hF := (h.analyticAt n (s • x)).fderiv.differentiableAt.hasFDerivAt
      have hPath := hF.comp_hasDerivAt s (hLine s)
      simpa only [Function.comp_apply, map_zero, add_zero, zero_add] using
        hPath.clm_apply (hasDerivAt_const s v)
    have hMean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hDer s).hasDerivWithinAt)
      (fun s hs => by simpa only [Real.norm_eq_abs] using hh s hs x v) hZero hu
    simp only [zero_smul, hGradZero v, sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1] at hMean
    refine hMean.trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2
      (mul_nonneg (mul_nonneg hC (weakNorm_nonneg x)) (weakNorm_nonneg v))
  constructor
  · have hDer (s : ℝ) :
        HasDerivAt (fun q : ℝ => f n (q • x)) (fderiv ℝ (f n) (s • x) x) s :=
      (h.analyticAt n (s • x)).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hLine s)
    have hMean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hDer s).hasDerivWithinAt)
      (fun s hs => by simpa only [Real.norm_eq_abs] using hGrad s hs x) hZero hOne
    simpa only [one_smul, zero_smul, hValueZero, sub_zero, Real.norm_eq_abs, abs_one,
      mul_one, pow_two, mul_assoc] using hMean
  · intro v
    simpa only [one_smul] using hGrad 1 hOne v

end QG.Scalar.Fields
