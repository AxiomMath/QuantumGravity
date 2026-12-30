import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellOperator

/-! Perturbation of the bounded trial rows near the incident energy band. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering

set_option autoImplicit false

/-- On the at most five near shells, the sum of the trial operators
costs at most the incident energy scale in norm. -/
theorem newton_near_perturb {H : Hilbert} {E : Spectrum H} {a ζ t : ℝ}
    {C : ℕ → Op H} (D : TrialShellBounds E C a ζ)
    (hζ : ζ ≤ 1/200) (ht : 0 < t) (I : Finset ℕ) (hI : I.card ≤ 5)
    (hnear : ∀ i ∈ I, a * (2 : ℝ)^i ≤ 4 * t) (d : ℝ) (u v : H.E) :
    ‖(∑ j ∈ I, C j v) - d • v‖ ≤
      ‖(∑ j ∈ I, C j u) - d • u‖ + (t + |d|) * ‖u - v‖ := by
  have hRow (j : ℕ) (hj : j ∈ I) : ‖C j‖ ≤ t / 5 := calc
    ‖C j‖ ≤ ζ * a * (2 : ℝ)^j / 6 := D.price j
    _ ≤ ζ * (4 * t) / 6 := by
      rw [mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnear j hj) D.price_nonneg) (by norm_num)
    _ ≤ (1/200 : ℝ) * (4 * t) / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hζ (by positivity)) (by norm_num)
    _ ≤ t / 5 := by linarith
  have hSum (x : H.E) : ‖∑ j ∈ I, C j x‖ ≤ t * ‖x‖ := calc
    ‖∑ j ∈ I, C j x‖ ≤ ∑ j ∈ I, ‖C j x‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ I, (t / 5) * ‖x‖ := by
      exact Finset.sum_le_sum (fun j hj => (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hRow j hj) (norm_nonneg _)))
    _ = (I.card : ℝ) * ((t / 5) * ‖x‖) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 : ℝ) * ((t / 5) * ‖x‖) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ = t * ‖x‖ := by ring
  have hDiff : ((∑ j ∈ I, C j u) - d • u) - ((∑ j ∈ I, C j v) - d • v) =
      (∑ j ∈ I, C j (u - v)) - d • (u - v) := by
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← smul_sub]
    simp only [map_sub]
  refine (norm_le_norm_add_norm_sub ((∑ j ∈ I, C j u) - d • u) _).trans (add_le_add le_rfl ?_)
  rw [hDiff, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hSum _) (by rw [norm_smul, Real.norm_eq_abs]))

end QG.Scalar.Laboratory
