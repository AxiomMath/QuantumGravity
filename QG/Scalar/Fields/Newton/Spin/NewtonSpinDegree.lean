import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Basic.Complex.BigOperators

/-! Collect the terms of a finite spin expansion by total degree. -/

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- Pairs of leg degrees within the two caps and of total degree `p`. -/
def newtonSpinDegree (m n p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (n + 1))).filter fun z => z.1 + z.2 = p

@[simp] theorem newtonSpinDegree_mem (m n p : ℕ) (z : ℕ × ℕ) :
    z ∈ newtonSpinDegree m n p ↔ z.1 ≤ m ∧ z.2 ≤ n ∧ z.1 + z.2 = p := by
  simp only [newtonSpinDegree, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, and_assoc]

theorem newtonSpinDegree_zero (m n : ℕ) : newtonSpinDegree m n 0 = {(0, 0)} := by
  apply Finset.ext
  rintro ⟨l, k⟩
  simp only [newtonSpinDegree_mem, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem newtonSpinDegree_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    newtonSpinDegree m n 1 = {(1, 0), (0, 1)} := by
  apply Finset.ext
  rintro ⟨l, k⟩
  simp only [newtonSpinDegree_mem, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Collect the double sum along the fibres of addition of the leg degrees. -/
theorem newton_spin_collect (m n : ℕ) (u : ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ p ∈ Finset.range (m + n + 1), u^p * ∑ z ∈ newtonSpinDegree m n p, F z.1 z.2) =
      ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1), u^(l + k) * F l k := by
  let S := (Finset.range (m + 1)) ×ˢ (Finset.range (n + 1))
  let term (z : ℕ × ℕ) := u^(z.1 + z.2) * F z.1 z.2
  have hMaps (z : ℕ × ℕ) (hz : z ∈ S) : z.1 + z.2 ∈ Finset.range (m + n + 1) := by
    obtain ⟨hl, hk⟩ := Finset.mem_product.mp hz
    have hl' := Finset.mem_range.mp hl
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ p ∈ Finset.range (m + n + 1), ∑ z ∈ newtonSpinDegree m n p, term z := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      simp only [term, (newtonSpinDegree_mem m n p z).mp hz |>.2.2]
    _ = ∑ z ∈ S, term z := Finset.sum_fiberwise_of_maps_to hMaps term
    _ = _ := Finset.sum_product _ _ term

/-- Only the two total-degree-one terms contribute to the slope at zero. -/
theorem newton_spin_slope {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u : ℝ) (F : ℕ → ℕ → ℂ) :
    HasDerivAt (fun s : ℝ => 2 * (∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
      (((s*u : ℝ) : ℂ)^(l + k)) * F l k).re) (2*u*(F 1 0 + F 0 1).re) 0 := by
  let c (p : ℕ) := ∑ z ∈ newtonSpinDegree m n p, F z.1 z.2
  have hFun : (fun s : ℝ => 2 * (∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
      (((s*u : ℝ) : ℂ)^(l + k)) * F l k).re) =
      fun s : ℝ => 2 * ∑ p ∈ Finset.range (m + n + 1), s^p * (u^p * (c p).re) := by
    funext s
    rw [← newton_spin_collect m n (((s*u : ℝ) : ℂ)) F, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_pow, mul_assoc, c]
  have hTerm (p : ℕ) : HasDerivAt (fun s : ℝ => s^p * (u^p * (c p).re))
      (if p = 1 then u * (c p).re else 0) 0 := by
    have hp := ((hasDerivAt_id' (0 : ℝ)).fun_pow p).mul_const (u^p * (c p).re)
    by_cases h1 : p = 1
    · subst p
      simpa using hp
    · have hZero : (p : ℝ) * (0 : ℝ)^(p-1) = 0 := by
        by_cases h : p = 0
        · simp [h]
        · have hPred : p - 1 ≠ 0 := by omega
          simp only [zero_pow hPred, mul_zero]
      simpa only [id_eq, mul_one, hZero, zero_mul, ite_eq_right h1] using hp
  have hSum := HasDerivAt.fun_sum (u := Finset.range (m + n + 1)) (fun p _ => hTerm p)
  have hOne : 1 ∈ Finset.range (m + n + 1) := Finset.mem_range.mpr (by omega)
  have hc : c 1 = F 1 0 + F 0 1 := by simp [c, newtonSpinDegree_one hm hn]
  rw [hFun]
  simpa [Finset.sum_ite_eq', hOne, hc, mul_assoc] using hSum.const_mul 2

end QG.Scalar.Fields
