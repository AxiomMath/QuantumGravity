import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

/-! Taylor control for a finite chain of approximate flow derivatives. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialGroup

open private rareReturn_flow_derivative_at from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

private theorem lateFlow_polynomial_derivative {c : Constants} {x : Realized c}
    (v : ℕ → x.H.E) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), (t ^ k / (k.factorial : ℝ)) • v k)
      (∑ k ∈ Finset.range n, (s ^ k / (k.factorial : ℝ)) • v (k + 1)) s := by
  have hpoly := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ =>
    ((hasDerivAt_pow k s).div_const (k.factorial : ℝ)).smul_const (v k)
  apply hpoly.congr_deriv
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]

private theorem lateFlow_taylor_on_unit {c : Constants} {x : Realized c}
    (F : Flow x) (v : ℕ → x.H.E) (n : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k < n, ∃ w, HasDerivAt (fun t => F.run t (v k)) w 0 ∧ ‖w - v (k + 1)‖ ≤ D)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖F.run s (v 0) - ∑ k ∈ Finset.range n, (s ^ k / (k.factorial : ℝ)) • v k‖ ≤
      ‖v n‖ + (n : ℝ) * D := by
  induction n generalizing v s with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_mul, add_zero,
      (F.run s).norm_map, le_refl]
  | succ n ih =>
    obtain ⟨w, hw, hwD⟩ := h 0 (Nat.zero_lt_succ n)
    let R (t : ℝ) :=
      F.run t (v 0) - ∑ k ∈ Finset.range (n + 1), (t ^ k / (k.factorial : ℝ)) • v k
    let R' (t : ℝ) :=
      F.run t w - ∑ k ∈ Finset.range n, (t ^ k / (k.factorial : ℝ)) • v (k + 1)
    let M := ‖v (n + 1)‖ + (n + 1 : ℝ) * D
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hd (t : ℝ) : HasDerivAt R (R' t) t :=
      (rareReturn_flow_derivative_at F hw t).sub (lateFlow_polynomial_derivative v n t)
    have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv R t‖ ≤ M := by
      have hShift := ih (fun k => v (k + 1)) (fun k hk => h (k + 1) (by omega)) t ht
      change ‖F.run t (v 1) - ∑ k ∈ Finset.range n, (t ^ k / (k.factorial : ℝ)) • v (k + 1)‖ ≤
        ‖v (n + 1)‖ + (n : ℝ) * D at hShift
      have hDiff : ‖F.run t w - F.run t (v 1)‖ ≤ D := by
        rw [← map_sub, (F.run t).norm_map]
        exact hwD
      rw [(hd t).deriv]
      change ‖F.run t w - _‖ ≤ M
      refine (norm_sub_le_norm_sub_add_norm_sub (F.run t w) (F.run t (v 1)) _).trans ?_
      dsimp only [M]
      linarith only [hDiff, hShift]
    have hzero : R 0 = 0 := by
      dsimp only [R]
      rw [Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [F.zero]
      · intro k _ hk
        rw [zero_pow hk, zero_div, zero_smul]
    have hmean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hd t).differentiableAt) hbound ⟨le_rfl, zero_le_one⟩ hs
    rw [hzero, sub_zero, sub_zero, Real.norm_of_nonneg hs.1] at hmean
    have hresult : ‖R s‖ ≤ M := hmean.trans (mul_le_of_le_one_right hM hs.2)
    simpa only [R, M, Nat.cast_succ] using hresult

/-- Each defect in the finite derivative chain contributes at most its
uniform norm bound to the Taylor remainder at flow time one. -/
theorem late_flow_taylor {c : Constants} {x : Realized c} (F : Flow x)
    (v : ℕ → x.H.E) (n : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ k < n, ∃ w, HasDerivAt (fun t => F.run t (v k)) w 0 ∧ ‖w - v (k + 1)‖ ≤ D) :
    ‖F.run 1 (v 0) - ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹) • v k‖ ≤
      ‖v n‖ + (n : ℝ) * D := by
  simpa only [one_pow, one_div] using lateFlow_taylor_on_unit F v n hD h 1 ⟨zero_le_one, le_rfl⟩

end QG.Scalar.Scattering
