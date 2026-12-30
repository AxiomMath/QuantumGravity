import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftLow

/-! A large centred shape leg with small recoil lies on a shift low face. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Fields
open Canonical.BindingRanges (centred shape)
open QG.Scalar.Dynamics.Radiation (ShiftLowTest)

set_option autoImplicit false

/-- On a positive-energy shell with small total recoil and at least
seven legs, a centred share of at least `3/10` forces a leg above one
quarter of the uncentred energy. -/
theorem triangle_leg {c : Constants} {n : ℕ} (k : Shell n) (hn : 7 ≤ n)
    (positive : 0 < Body.energy c k)
    (recoil : ‖Body.momentum c k‖ ≤ Body.energy c k / 10)
    (large : ∃ i, (3/10 : ℝ) ≤ ‖shape k i‖) :
    ∃ i, Body.energy c k / 4 < frequency c (k i) := by
  obtain ⟨i, hi⟩ := large
  let N : ℝ := n
  let a : Space3 := N⁻¹ • ∑ j, k j
  let S := ∑ j, ‖centred k j‖
  let D := ∑ j, ‖k j‖
  have hN : 7 ≤ N := by
    change (7 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hN₀ : 0 < N := by linarith only [hN]
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hEnergy : Body.energy c k = c.length * D := by
    simp only [Body.energy, frequency, Finset.mul_sum, D]
  have hD : 0 < D := by
    rw [hEnergy] at positive
    by_contra! hNonpositive
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hLength.le hNonpositive)) positive
  have hMomentum : ‖∑ j, k j‖ ≤ D / 10 := by
    rw [Body.momentum, hEnergy, norm_smul, Real.norm_of_nonneg hLength.le, mul_div_assoc]
      at recoil
    exact le_of_mul_le_mul_left recoil hLength
  have hMean : N * ‖a‖ ≤ D / 10 := by
    rw [show ‖a‖ = N⁻¹ * ‖∑ j, k j‖ by
      simp only [a, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN₀.le)],
      ← mul_assoc, mul_inv_cancel₀ hN₀.ne', one_mul]
    exact hMomentum
  have hMeanSeven : 7 * ‖a‖ ≤ N * ‖a‖ :=
    mul_le_mul_of_nonneg_right hN (norm_nonneg _)
  have hSum : D ≤ S + N * ‖a‖ := calc
    D ≤ ∑ j, (‖centred k j‖ + ‖a‖) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [centred, a, N, sub_add_cancel] using norm_add_le (centred k j) a
    _ = S + N * ‖a‖ := by simp [Finset.sum_add_distrib, S, N, nsmul_eq_mul]
  have hS : 0 < S := by linarith only [hD, hMean, hSum]
  have hShape : S * ‖shape k i‖ = ‖centred k i‖ := by
    change S * ‖S⁻¹ • centred k i‖ = ‖centred k i‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le), ← mul_assoc,
      mul_inv_cancel₀ hS.ne', one_mul]
  have hLarge : S * (3/10 : ℝ) ≤ ‖centred k i‖ :=
    (mul_le_mul_of_nonneg_left hi hS.le).trans_eq hShape
  have hLeg : ‖centred k i‖ ≤ ‖k i‖ + ‖a‖ := norm_sub_le _ _
  have hQuarter : D / 4 < ‖k i‖ := by
    linarith only [hD, hMean, hMeanSeven, hSum, hLarge, hLeg]
  refine ⟨i, ?_⟩
  change Body.energy c k / 4 < c.length * ‖k i‖
  rw [hEnergy, mul_div_assoc]
  exact mul_lt_mul_of_pos_left hQuarter hLength

/-- The same shell lies on a shift low face, including at
nonpositive energy where the energy threshold applies. -/
theorem triangle_low {c : Constants} {K : ℝ} (hK : 100 ≤ K) (w : ℝ → ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop)) {n : ℕ}
    (k : Shell n) (σ : Spins n) (hn : 7 ≤ n)
    (recoil : ‖Body.momentum c k‖ ≤ Body.energy c k / 10)
    (large : ∃ i, (3/10 : ℝ) ≤ ‖shape k i‖) :
    ShiftLowTest c K w patch n k σ := by
  by_cases hEnergy : 0 < Body.energy c k
  · exact Or.inr (Or.inr (Or.inr (Or.inl (triangle_leg k hn hEnergy recoil large))))
  · exact Or.inl ((le_of_not_gt hEnergy).trans ((by norm_num : (0 : ℝ) ≤ 100).trans hK))

end QG.Scalar.Integration.RegisteredShift
