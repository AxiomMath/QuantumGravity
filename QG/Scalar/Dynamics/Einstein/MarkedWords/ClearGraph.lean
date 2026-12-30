import QG.Scalar.Dynamics.Einstein.MarkedWords.ClearSeries

/-! Ordinary energy of a clear series at its original dyadic caps. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false

/-- The clear energy caps spend dyadic order `23/9` on the `23/15` graph.
The stronger `46/15` budget bounds the resulting graph of the entire sum. -/
theorem ClearSeries.ordinary_graph {c : Constants} {R : ShiftRows c} {K : ℝ} (hK : 1 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ {v : completedHilbert.E} {P : ℝ}, 0 ≤ P →
      R.ClearSeries (46/15) K v P → (base c).F.energy.graphBound (23/15) v (C*P) := by
  let q : ℝ := 23/15
  let σ : ℝ := 5/3
  let C := 2 * (1+K)^q
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow (by linarith) (by norm_num [q]))
  refine ⟨C, hC, ?_⟩
  rintro v P hP ⟨z, hSum, hCaps, hBudget⟩
  have hPrice : σ*q ≤ (46/15 : ℝ) := by norm_num [σ, q]
  have hSquare (I : Finset ℕ) : ∑ j ∈ I, (r j^(σ*q)*‖z j‖)^2 ≤ P^2 := by
    apply le_trans _ (hBudget I)
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := r_one_le j
    exact pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hj) _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hj hPrice) (norm_nonneg _)) 2
  let E : Spectrum completedHilbert := (base c).F.energy
  have hE : E.nonnegative := (freeOrbit (base c).F c.quantum).positive
  have hCap (j : ℕ) : E.P (Iic (K*r j^σ)) (z j) = z j := (hCaps j).2.1
  obtain ⟨u, hu, b, hb, hbN⟩ := response_capped_power_series E hE
    (show 0 ≤ σ by norm_num [σ]) (show 0 ≤ q by norm_num [q])
    (show 1 ≤ σ*q by norm_num [σ, q]) (zero_le_one.trans hK) z hCap
    (summable_of_sum_le (fun j => sq_nonneg (r j^(σ*q)*‖z j‖)) hSquare)
  have hNorm := Real.sqrt_le_sqrt
    (Real.tsum_le_of_sum_le (fun j => sq_nonneg (r j^(σ*q)*‖z j‖)) hSquare)
  rw [Real.sqrt_sq hP] at hNorm
  rw [hu.unique hSum] at hb
  exact ⟨b, hb, hbN.trans (mul_le_mul_of_nonneg_left hNorm (zero_le_one.trans hC))⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
