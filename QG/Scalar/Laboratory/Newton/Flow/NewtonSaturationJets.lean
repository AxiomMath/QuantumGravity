import QG.Scalar.Laboratory.Newton.Flow.NewtonJets
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Bounds for a selected saturation polynomial on its approximation interval. -/

noncomputable section

open scoped ContDiff Polynomial

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- The zeroth and first approximation inequalities on the saturation interval. -/
theorem newton_saturation_identity_error {p : ℝ[X]} {S y : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (h : ∀ n ≤ j, ∀ u ∈ Set.Icc (-S) S,
      |iteratedDeriv n p.eval u - iteratedDeriv n id u| ≤ Real.exp (-8 * (j : ℝ)^4) * S)
    (hy : y ∈ Set.Icc (-S) S) :
    |p.eval y - y| ≤ Real.exp (-8 * (j : ℝ)^4) * S ∧
      |deriv p.eval y - 1| ≤ Real.exp (-8 * (j : ℝ)^4) * S := by
  constructor
  · simpa only [iteratedDeriv_zero, id_eq] using h 0 (Nat.zero_le j) y hy
  · simpa only [iteratedDeriv_one, deriv_id] using h 1 hj y hy

private theorem saturation_smooth (p : ℝ[X]) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m p.eval) := by
  have hp : ContDiff ℝ ∞ p.eval := by
    simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m hp

/-- After taking (m) scalar derivatives, the remaining strong jet
through order (k) costs at most two on the original approximation interval. -/
theorem newton_saturation_outer_jets {p : ℝ[X]} {S y : ℝ} {k m j : ℕ}
    (hS : S ≤ 1) (hkm : k + m ≤ j)
    (h : ∀ n ≤ j, ∀ u ∈ Set.Icc (-S) S,
      |iteratedDeriv n p.eval u - iteratedDeriv n id u| ≤ Real.exp (-8 * (j : ℝ)^4) * S)
    (hy : y ∈ Set.Icc (-S) S) :
    NewtonJets k y (iteratedDeriv m p.eval) 2 := by
  have hS₀ : 0 ≤ S := (abs_nonneg y).trans (abs_le.mpr hy)
  have hExp : Real.exp (-8 * (j : ℝ)^4) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
  have hError : Real.exp (-8 * (j : ℝ)^4) * S ≤ 1 :=
    (mul_le_of_le_one_left hS₀ hExp).trans hS
  refine ⟨saturation_smooth p m, fun i hi => ?_⟩
  have hshift : iteratedDeriv i (iteratedDeriv m p.eval) = iteratedDeriv (i + m) p.eval := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hId : |iteratedDeriv (i + m) id y| ≤ 1 := by
    rw [iteratedDeriv_id]
    split_ifs
    · exact (abs_le.mpr hy).trans hS
    · norm_num
    · norm_num
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hshift, Real.norm_eq_abs]
  have hDiff := (h (i + m) ((Nat.add_le_add_right hi m).trans hkm) y hy).trans hError
  calc
    _ = |(iteratedDeriv (i + m) p.eval y - iteratedDeriv (i + m) id y) +
          iteratedDeriv (i + m) id y| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hId, hDiff])

/-- The condition that the saturation vanishes at zero gives a relative
bound throughout the approximation interval. -/
theorem newton_saturation_value_bound {p : ℝ[X]} {S y : ℝ} {j : ℕ}
    (hS : S ≤ 1) (hj : 1 ≤ j) (hp₀ : p.eval 0 = 0)
    (h : ∀ n ≤ j, ∀ u ∈ Set.Icc (-S) S,
      |iteratedDeriv n p.eval u - iteratedDeriv n id u| ≤ Real.exp (-8 * (j : ℝ)^4) * S)
    (hy : y ∈ Set.Icc (-S) S) :
    ‖p.eval y‖ ≤ 2 * ‖y‖ := by
  have hS₀ : 0 ≤ S := (abs_nonneg y).trans (abs_le.mpr hy)
  have hzero : (0 : ℝ) ∈ Set.Icc (-S) S := ⟨neg_nonpos.mpr hS₀, hS₀⟩
  have hslope (u : ℝ) (hu : u ∈ Set.Icc (-S) S) : ‖deriv p.eval u‖ ≤ 2 := by
    simpa only [iteratedDeriv_one] using
      (newton_saturation_outer_jets (k := 0) (m := 1) hS hj h hu).value
  have hp : Differentiable ℝ p.eval := by
    have hSmooth : ContDiff ℝ ∞ p.eval := by
      simpa only [iteratedDeriv_zero] using saturation_smooth p 0
    exact hSmooth.differentiable (by simp)
  simpa only [hp₀, sub_zero] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ => hp u) hslope (convex_Icc (-S) S) hzero hy

end QG.Scalar.Laboratory
