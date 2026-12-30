import QG.ScalarModel.Fock
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Tensor interpolation by the product of the annular tent weights. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel

/-- Interpolate a shell amplitude by a finite separated sum, with error
uniform in the number of legs. -/
theorem late_tent_product {n : ℕ} {δ B μ D : ℝ} (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (I : Finset Space3) (χ : Space3 → Space3 → ℝ)
    (hχ : ∀ p ∈ I, ∀ x, 0 ≤ χ p x) (hs : ∀ p ∈ I, ∀ x, χ p x ≠ 0 → ‖x-p‖ ≤ μ)
    (h₁ : ∀ x, ∑ p ∈ I, χ p x ≤ 1) (he : ∀ x, ‖x‖ ∈ Icc (2*δ) B → ∑ p ∈ I, χ p x = 1)
    (F : Shell n → ℂ) (hl : ∀ k l, ‖F k - F l‖ ≤ D*‖k-l‖)
    (hb : ∀ k, F k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc (2*δ) B) (k : Shell n) :
    ‖F k - ∑ p : Fin n → ↥I, F (fun i => (p i).val) * ∏ i, (χ (p i).val (k i) : ℂ)‖ ≤ D*μ := by
  let q (p : Fin n → ↥I) : Shell n := fun i => (p i).val
  let w (p : Fin n → ↥I) : ℝ := ∏ i, χ (p i).val (k i)
  have hWeight (p : Fin n → ↥I) : 0 ≤ w p :=
    Finset.prod_nonneg fun i _ => hχ (p i).val (p i).property (k i)
  have hSum : (∑ p, w p) = ∏ i, ∑ p ∈ I, χ p (k i) := by
    calc
      _ = ∏ i : Fin n, ∑ p : ↥I, χ p.val (k i) :=
        (Fintype.prod_sum (fun (i : Fin n) (p : ↥I) => χ p.val (k i))).symm
      _ = _ := Finset.prod_congr rfl (fun i _ =>
        (Finset.sum_subtype I (fun _ => Iff.rfl) (fun p => χ p (k i))).symm)
  have hTotal : (∑ p, w p) ≤ 1 := by
    rw [hSum]
    exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg (fun p hp => hχ p hp (k i)))
      (fun i _ => h₁ (k i))
  have hScale : F k * ((↑(∑ p, w p)) : ℂ) = F k := by
    by_cases hk : F k = 0
    · rw [hk, zero_mul]
    have hExact : (∑ p, w p) = 1 := by
      rw [hSum]
      exact Finset.prod_eq_one (fun i _ => he (k i) (hb k hk i))
    rw [hExact, Complex.ofReal_one, mul_one]
  have hCast (p : Fin n → ↥I) : (w p : ℂ) = ∏ i, (χ (p i).val (k i) : ℂ) := by
    simp only [w, Complex.ofReal_prod]
  have hDiff : F k - (∑ p, F (q p) * (w p : ℂ)) = ∑ p, (F k - F (q p)) * (w p : ℂ) := by
    calc
      _ = F k * ((↑(∑ p, w p)) : ℂ) - ∑ p, F (q p) * (w p : ℂ) := by rw [hScale]
      _ = _ := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have hDistance (p : Fin n → ↥I) (hp : w p ≠ 0) : ‖k-q p‖ ≤ μ := by
    apply (pi_norm_le_iff_of_nonneg hμ).mpr
    intro i
    exact hs (p i).val (p i).property (k i) ((Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ _))
  change ‖F k - ∑ p, F (q p) * ∏ i, (χ (p i).val (k i) : ℂ)‖ ≤ D*μ
  simp only [← hCast, hDiff]
  calc
    _ ≤ ∑ p, (D*μ)*w p := by
      refine norm_sum_le_of_le _ fun p _ => ?_
      by_cases hp : w p = 0
      · simp only [hp, Complex.ofReal_zero, mul_zero, norm_zero, le_rfl]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWeight p)]
      exact mul_le_mul_of_nonneg_right
        ((hl k (q p)).trans (mul_le_mul_of_nonneg_left (hDistance p hp) hD)) (hWeight p)
    _ = (D*μ)*∑ p, w p := by rw [Finset.mul_sum]
    _ ≤ (D*μ)*1 := mul_le_mul_of_nonneg_left hTotal (mul_nonneg hD hμ)
    _ = _ := mul_one _

end QG.Scalar.Scattering
