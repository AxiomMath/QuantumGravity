import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadApproximation

/-! Joint-column approximation of the scaled derivative on a signed arc. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral QG.Scalar.Dynamics QG.Scalar.Dynamics.Radiation
open private broadVacuum_error_sum from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

set_option autoImplicit false

/-- The residual at any selected integer cutoff gives arbitrary inverse-power
accuracy for a joint column representing the scaled derivative. -/
theorem high_arc_rapid {H : Hilbert} {E : Spectrum H} {L q : ℕ → ℝ}
    {e : ℕ → H.E} {f : ℕ → ℝ → H.E} {U : ℕ → Unitary H H}
    (hL : Tendsto L atTop atTop)
    (he : BroadApproxColumn E L (fun n => (L n : ℂ) • e n)) (κ : ℂ)
    (hd : ∀ k : ℕ, ∀ᶠ n in atTop, ∃ r : H.E,
      ‖r‖ ≤ L n * (((L n)^k)⁻¹ * L n) ∧
        HasDerivAt (f n) (U n (κ • (e n + r))) (q n)) :
    ∀ p > (0 : ℝ), ∃ u, Einstein.JointColumn E L u ∧
      ∀ᶠ n in atTop, ∃ d : H.E, HasDerivAt (f n) (U n d) (q n) ∧
        ‖(L n : ℂ) • d - u n‖ ≤ (L n)^(-p) := by
  intro p hp
  obtain ⟨k, hk⟩ := exists_nat_ge (p + 5)
  obtain ⟨u, hu, hApprox⟩ := (he.smul hL κ) (p + 1) (by positivity)
  refine ⟨u, hu, ?_⟩
  filter_upwards [hd k, hApprox, hL.eventually_ge_atTop 2, hL.eventually_ge_atTop ‖κ‖]
    with n hDerivative hColumn hScale hCoeff
  obtain ⟨r, hr, hDerivative⟩ := hDerivative
  refine ⟨κ • (e n + r), hDerivative, ?_⟩
  have hPos : 0 < L n := (by norm_num : (0 : ℝ) < 2).trans_le hScale
  have hOne : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 2).trans hScale
  have hRate : L n * (L n * (L n * (((L n)^k)⁻¹ * L n))) ≤ L n^(-(p+1)) := calc
    _ = (L n)^(4 : ℕ) * ((L n)^k)⁻¹ := by ring
    _ = (L n)^(4 - (k : ℝ)) := by
      rw [← Real.rpow_natCast (L n) 4, ← Real.rpow_natCast (L n) k,
        ← Real.rpow_neg hPos.le, ← Real.rpow_add hPos, sub_eq_add_neg]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hOne (by linarith only [hk])
  have hResidual : ‖(L n : ℂ) • (κ • r)‖ ≤ L n^(-(p+1)) := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hPos.le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hCoeff hr (norm_nonneg _) hPos.le)
      hPos.le).trans hRate
  have hDiff : (L n : ℂ) • (κ • (e n + r)) - κ • ((L n : ℂ) • e n) =
      (L n : ℂ) • (κ • r) := by
    rw [smul_add, smul_add, smul_comm (L n : ℂ) κ (e n), add_sub_cancel_left]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (κ • ((L n : ℂ) • e n)) _).trans ?_
  rw [hDiff]
  exact (add_le_add hResidual hColumn).trans (broadVacuum_error_sum hScale)

end QG.Scalar.Fields
