import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Polynomial slopes from an interior first-derivative bound and a global
value bound on the spectral interval. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- A local first-derivative bound suffices at a centre separated from the
edge of that local interval. The value bound handles the remaining points. -/
theorem newton_polynomial_slope (p : ℝ[X]) {C d B D t : ℝ} (hd : 0 < d) (hdC : d ≤ C)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (ht : |t| ≤ d / 2)
    (hVal : ∀ s ∈ Icc (-C) C, |p.eval s| ≤ B)
    (hDeriv : ∀ s ∈ Icc (-d) d, |deriv p.eval s| ≤ D) :
    ∀ s ∈ Icc (-C) C, |p.eval s - p.eval t| ≤ (D + 4 * B / d) * |s - t| := by
  have htNear : t ∈ Icc (-d) d := abs_le.mp (ht.trans (by linarith))
  have htWide : t ∈ Icc (-C) C := ⟨(neg_le_neg hdC).trans htNear.1, htNear.2.trans hdC⟩
  have hCoeff : 0 ≤ 4 * B / d := by positivity
  intro s hs
  by_cases hNear : s ∈ Icc (-d) d
  · have hMean : |p.eval s - p.eval t| ≤ D * |s - t| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc (-d) d).norm_image_sub_le_of_norm_deriv_le
          (fun x _ => p.differentiableAt (x := x))
          (fun x hx => by simpa only [Real.norm_eq_abs] using hDeriv x hx) htNear hNear
    exact hMean.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCoeff) (abs_nonneg _))
  · have hds : d ≤ |s| := (lt_of_not_ge fun h => hNear (abs_le.mp h)).le
    have hSep : d / 2 ≤ |s - t| := by
      linarith only [hds, ht, abs_sub_abs_le_abs_sub s t]
    calc
      |p.eval s - p.eval t| ≤ B + B := (abs_sub _ _).trans (add_le_add (hVal s hs) (hVal t htWide))
      _ = (4 * B / d) * (d / 2) := by field_simp; ring
      _ ≤ (4 * B / d) * |s - t| := mul_le_mul_of_nonneg_left hSep hCoeff
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (abs_nonneg _)

/-- The selected saturation's first jet gives a derivative bound of two
on its identity collar once the stated exponential error is at most one. -/
theorem newton_saturation_deriv_bound (p : ℝ[X]) (j : ℕ) {b₀ a : ℝ}
    (hSmall : Real.exp (-8 * (j : ℝ) ^ 4) * (b₀ * a ^ 3) ≤ 1)
    (hJet : ∀ s ∈ Icc (-(b₀ * a ^ 3)) (b₀ * a ^ 3),
      |iteratedDeriv 1 p.eval s - iteratedDeriv 1 id s| ≤
        Real.exp (-8 * (j : ℝ) ^ 4) * b₀ * a ^ 3) :
    ∀ s ∈ Icc (-(b₀ * a ^ 3)) (b₀ * a ^ 3), |deriv p.eval s| ≤ (2 : ℝ) := by
  intro s hs
  have h := hJet s hs
  rw [iteratedDeriv_one, iteratedDeriv_one, deriv_id, mul_assoc] at h
  have hClose := h.trans hSmall
  calc
    |deriv p.eval s| = |(deriv p.eval s - 1) + 1| := by rw [sub_add_cancel]
    _ ≤ |deriv p.eval s - 1| + |(1 : ℝ)| := abs_add_le _ _
    _ ≤ 2 := by rw [abs_one]; linarith

/-- The selected slack's first jet and a smooth-transition derivative bound
give the derivative bound on the entire approximated interval. -/
theorem newton_slack_deriv_bound (p : ℝ[X]) (j : ℕ) {C a height T : ℝ} (ha : 0 < a)
    (hHeight : 1 ≤ height) (hT : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ T)
    (hJet : ∀ s ∈ Icc (-C) C,
      |iteratedDeriv 1 p.eval s -
        iteratedDeriv 1 (fun u => Real.smoothTransition (height * u / a ^ 3 - 1)) s| ≤
        Real.exp (-8 * (j : ℝ) ^ 4)) :
    ∀ s ∈ Icc (-C) C, |deriv p.eval s| ≤ 1 + T * (height / a ^ 3) := by
  intro s hs
  have hHeight₀ := zero_lt_one.trans_le hHeight
  have hExp : Real.exp (-8 * (j : ℝ) ^ 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (pow_nonneg (Nat.cast_nonneg j) 4))
  let f (u : ℝ) := Real.smoothTransition (height * u / a ^ 3 - 1)
  have hAff : HasDerivAt (fun u : ℝ => height * u / a ^ 3 - 1) (height / a ^ 3) s := by
    simpa only [mul_one] using (((hasDerivAt_id' s).const_mul height).div_const (a ^ 3)).sub_const 1
  have hDiff : DifferentiableAt ℝ Real.smoothTransition (height * s / a ^ 3 - 1) :=
    Real.smoothTransition.contDiff.differentiable_one _
  have hRef : |deriv f s| ≤ T * (height / a ^ 3) := by
    have hFormula : deriv f s = deriv Real.smoothTransition (height * s / a ^ 3 - 1) *
        (height / a ^ 3) := by
      have hComp := hDiff.hasDerivAt.comp s hAff
      change deriv (Real.smoothTransition ∘ fun u : ℝ => height * u / a ^ 3 - 1) s = _
      exact hComp.deriv
    rw [hFormula, abs_mul, abs_of_nonneg (by positivity : 0 ≤ height / a ^ 3)]
    exact mul_le_mul_of_nonneg_right (hT _) (by positivity)
  have hClose : |deriv p.eval s - deriv f s| ≤ 1 := by
    simpa only [iteratedDeriv_one, f] using (hJet s hs).trans hExp
  calc
    |deriv p.eval s| = |(deriv p.eval s - deriv f s) + deriv f s| := by rw [sub_add_cancel]
    _ ≤ |deriv p.eval s - deriv f s| + |deriv f s| := abs_add_le _ _
    _ ≤ _ := add_le_add hClose hRef

end QG.Scalar.Fields
