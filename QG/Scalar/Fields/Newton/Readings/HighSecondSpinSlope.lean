import QG.Scalar.Fields.Newton.Spin.NewtonSpinDegree

/-! The degree-two part of a finite spin expansion gives the second
derivative on the real label line. -/

open Filter
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

private theorem newtonSpinDegree_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    newtonSpinDegree m n 2 = {(2, 0), (1, 1), (0, 2)} := by
  apply Finset.ext
  rintro ⟨l, k⟩
  simp only [newtonSpinDegree_mem, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- The `(2,0)`, `(1,1)`, and `(0,2)` spin blocks give the ordinary
second derivative at zero, including the real rescaling of the line. -/
theorem high_second_spin_slope (m n : ℕ) (u : ℝ) (F : ℕ → ℕ → ℂ) :
    let g (s : ℝ) := 2 * (∑ l ∈ Finset.range ((m+2)+1), ∑ k ∈ Finset.range ((n+2)+1),
      (((s*u : ℝ) : ℂ) ^ (l+k)) * F l k).re
    (∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ g r) ∧
      HasDerivAt (deriv g) (4*u^2 * (F 2 0 + F 1 1 + F 0 2).re) 0 := by
  intro g
  let R := Finset.range ((m+2) + (n+2) + 1)
  let c (p : ℕ) := ∑ z ∈ newtonSpinDegree (m+2) (n+2) p, F z.1 z.2
  have hFun : g = fun s : ℝ => 2 * ∑ p ∈ R, s^p * (u^p * (c p).re) := by
    funext s
    change 2 * (∑ l ∈ Finset.range (m+2+1), ∑ k ∈ Finset.range (n+2+1),
      (((s*u : ℝ) : ℂ) ^ (l+k)) * F l k).re = _
    rw [← newton_spin_collect (m+2) (n+2) (((s*u : ℝ) : ℂ)) F, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_pow, mul_assoc, c]
  have hFirst (s : ℝ) :
      HasDerivAt (fun x : ℝ => 2 * ∑ p ∈ R, x^p * (u^p * (c p).re))
        (2 * ∑ p ∈ R, (p : ℝ) * s^(p-1) * (u^p * (c p).re)) s := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro p _
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id' s).fun_pow p).mul_const (u^p * (c p).re))
  have hSecond (p : ℕ) :
      HasDerivAt (fun s : ℝ => (p : ℝ) * s^(p-1) * (u^p * (c p).re))
        (if p = 2 then 2 * (u^2 * (c p).re) else 0) 0 := by
    have h := ((((hasDerivAt_id' (0 : ℝ)).fun_pow (p-1)).const_mul (p : ℝ)).mul_const
      (u^p * (c p).re))
    by_cases h2 : p = 2
    · subst p
      norm_num at h ⊢
      exact h
    · have hZero : ((p-1 : ℕ) : ℝ) * (0 : ℝ)^((p-1)-1) = 0 := by
        by_cases h1 : p ≤ 1
        · simp [Nat.sub_eq_zero_of_le h1]
        · have hPositive : p - 1 - 1 ≠ 0 := by omega
          simp [zero_pow hPositive]
      simpa only [id_eq, mul_one, hZero, mul_zero, zero_mul, ite_eq_right h2] using h
  have hTwo : 2 ∈ R := Finset.mem_range.mpr (by omega)
  have hc : c 2 = F 2 0 + F 1 1 + F 0 2 := by
    simp [c, newtonSpinDegree_two (m := m+2) (n := n+2) (by omega) (by omega), add_assoc]
  rw [hFun]
  refine ⟨.of_forall (fun s => (hFirst s).differentiableAt), ?_⟩
  rw [show deriv (fun x : ℝ => 2 * ∑ p ∈ R, x^p * (u^p * (c p).re)) = _ from
    funext fun s => (hFirst s).deriv]
  have h := (HasDerivAt.fun_sum (u := R) (fun p _ => hSecond p)).const_mul 2
  simp only [Finset.sum_ite_eq', hTwo, ite_true, hc] at h
  convert h using 1
  ring

end QG.Scalar.Fields
