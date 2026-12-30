import QG.Scalar.Dynamics.Einstein.MarkedWords.FixedRow

/-! Summing fixed shell motion over the large retained rows. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical.BodyPlacement QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false

/-- A fixed motion clears a retained sum whose ordinary dyads are all
at least the input radius, with a uniform cap and rapid error at that radius. -/
theorem Enclosed.fixed_sum {c : Constants} {R : ShiftRows c} (hr : R.Enclosed)
    {U : ProbeFamily} (h : ShellFamily c U)
    {K N : ℝ} (hK : 1 ≤ K) (hN : 0 ≤ N) :
    ∃ D ≥ (1 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ a : ProbePoint, ∀ v, R.Retained (K * r j) v →
      (∀ i, R.col v i ≠ 0 → r j ≤ (2 : ℝ)^i.2.2) →
      ∃ z, R.Clear (D * r j) z ∧ ShiftCap c (D * (r j)^(5/3 : ℝ)) z ∧
        ‖U a v - z‖ ≤ (r j)^(-N) * ‖v‖ := by
  obtain ⟨M, hM, _, _, _, _, d₀, _, hRow⟩ := hr.fixed_row h (N := N+3) (by positivity)
  obtain ⟨B, hB, hPrice⟩ := sharp_shift_rows_price c R.hC R.hR
  obtain ⟨C, _, hSum⟩ := sharp_shift_rows_sum c R.hC R.hR
  let D := max (M*K) (M*(B*K^(5/3 : ℝ)))
  have hD : 1 ≤ D := (one_le_mul_of_one_le_of_one_le hM hK).trans (le_max_left _ _)
  have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨D, hD, ?_⟩
  filter_upwards [ht.eventually_ge_atTop d₀, ht.eventually_ge_atTop C] with j hj₀ hjC
  intro a v hv hDyad
  obtain ⟨I, hI, hv⟩ := hv
  have hj₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hj : 0 ≤ r j := zero_le_one.trans hj₁
  let d (i : ResponseRetainedRow) : ℝ := 2^i.2.2
  have hApprox (i : ResponseRetainedRow) (hi : i ∈ I) :
      ∃ z, R.Clear (D*r j) z ∧ ShiftCap c (D*(r j)^(5/3 : ℝ)) z ∧
        ‖U a (R.col v i) - z‖ ≤ (d i)^(-(N+3))*‖R.col v i‖ := by
    obtain ⟨hNonzero, hRadius⟩ := hI i hi
    obtain ⟨z, hClear, hCap, hErr, _⟩ := hRow a v i (hj₀.trans (hDyad i hNonzero)) hNonzero
    have hRadius₀ : 0 ≤ r i.2.1 := by unfold r; positivity
    have hUpper : d i ≤ B*(K*r j)^(5/3 : ℝ) :=
      (hPrice R.patch R.top R.order v i hNonzero).2.1.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRadius₀ hRadius (by norm_num))
          (zero_le_one.trans hB))
    refine ⟨z, hClear.mono ?_, hCap.mono ?_, hErr⟩
    · calc
        _ ≤ M*(K*r j) := mul_le_mul_of_nonneg_left hRadius (zero_le_one.trans hM)
        _ = (M*K)*r j := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hj
    · calc
        _ ≤ M*(B*(K*r j)^(5/3 : ℝ)) := mul_le_mul_of_nonneg_left hUpper (zero_le_one.trans hM)
        _ = (M*(B*K^(5/3 : ℝ)))*(r j)^(5/3 : ℝ) := by
          rw [Real.mul_rpow (zero_le_one.trans hK) hj]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj _)
  choose! z hz using hApprox
  refine ⟨∑ i ∈ I, z i, Clear.sum (fun i hi => (hz i hi).1),
    ShiftCap.sum (fun i hi => (hz i hi).2.1), ?_⟩
  have hMap : U a v = ∑ i ∈ I, U a (R.col v i) :=
    (congrArg (U a) hv.symm).trans (map_sum (U a) _ _)
  calc
    _ = ‖∑ i ∈ I, (U a (R.col v i) - z i)‖ := by rw [hMap, Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ I, ‖U a (R.col v i) - z i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, (d i)^(-(N+3))*‖R.col v i‖ := Finset.sum_le_sum fun i hi => (hz i hi).2.2
    _ ≤ C*(r j)^(-(N+1))*‖v‖ := by
      simpa only [d, col, show N+1+2 = N+3 by ring] using!
        hSum R.patch R.top R.order v I (N := N+1) hj₁ (by positivity) (fun i _ => hDyad i)
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_absorb_dyad hj₁ hjC) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation.ShiftRows
