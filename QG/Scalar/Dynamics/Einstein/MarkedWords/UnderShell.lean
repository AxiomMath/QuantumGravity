import QG.Scalar.Dynamics.Radiation.Shifts.ShiftConfined
import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedShell

/-! Propagated shells for waves confined at a multiple of the original price. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private freeTotal_eq_mass_mul mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false

/-- Ordinary and retained pieces of an `Under` column obey one propagated
shell bound at the original dyadic price. -/
theorem under_propagated_shell {c : Constants} (R : ShiftRows c) {K : ℝ} (hK : 1 ≤ K) :
    ∃ D ≥ (1 : ℝ), ∀ j v, R.Under (K * r j) v →
      ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
        ResponsePropagationShell c D (r j) k := by
  obtain ⟨B, hB, hRetained⟩ := response_retained_test_shell (c := c) R.hC
  let D := max (B * K) (K / c.mass)
  have hBK : B * K ≤ D := le_max_left _ _
  have hDK : K / c.mass ≤ D := le_max_right _ _
  have hD : 1 ≤ D := (one_le_mul_of_one_le_of_one_le hB hK).trans hBK
  have hD₀ := zero_le_one.trans hD
  have hB₀ := zero_le_one.trans hB
  have hBD : B ≤ D := (le_mul_of_one_le_right hB₀ hK).trans hBK
  have hMass : 0 < c.mass := mass_pos
  refine ⟨D, hD, fun j v hv n => ?_⟩
  have hj := r_one_le j
  have hj₀ := zero_le_one.trans hj
  filter_upwards [hv n] with k hk hWave
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hWave
  rcases hk σ hσ with hOrd | ⟨i, hi, hPrice⟩
  · let d := (r j) ^ (5/3 : ℝ)
    have hd : 1 ≤ d := Real.one_le_rpow hj (by norm_num)
    have hPower (s : ℝ) (hs : 1 ≤ (5/3 : ℝ) * s) : r j ≤ d ^ s := by
      dsimp only [d]
      rw [← Real.rpow_mul hj₀]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hj hs
    have hEnergy : Body.energy c k ≤ (K / c.mass) * r j := by
      rw [freeTotal_eq_mass_mul, mul_comm c.mass] at hOrd
      calc
        _ ≤ (K * r j) / c.mass := (le_div_iff₀ hMass).2 hOrd
        _ = _ := by ring
    refine ⟨d, hd, ?_, ?_, Or.inl ⟨∅, ?_, ?_⟩⟩
    · dsimp only [d]
      rw [← Real.rpow_mul hj₀, show (5/3 : ℝ) * (3/5) = 1 by norm_num, Real.rpow_one]
      exact le_mul_of_one_le_left hj₀ hD
    · have hjd : r j ≤ d := by simpa only [Real.rpow_one] using hPower 1 (by norm_num)
      exact hEnergy.trans (mul_le_mul hDK hjd hj₀ hD₀)
    · have hEmpty : (responseBandSums c ∅ k).1 = Body.energy c k := by
        simp [responseBandSums, Body.energy]
      rw [hEmpty]
      exact hEnergy.trans (mul_le_mul hDK (hPower _ (by norm_num)) hj₀ hD₀)
    · simpa [responseBandSums] using
        (mul_nonneg hD₀ (Real.rpow_nonneg (zero_le_one.trans hd) (17/20 : ℝ)))
  · obtain ⟨d, hd, hPrice', hEnergy, hBands⟩ :=
      hRetained R.hR R.patch i k σ (R.selected_test hi).2
    have hd₀ := zero_le_one.trans hd
    have hPriceD : d ^ (3/5 : ℝ) ≤ D * r j := calc
      _ ≤ B * r i.2.1 := hPrice'
      _ ≤ B * (K * r j) := mul_le_mul_of_nonneg_left hPrice hB₀
      _ = (B * K) * r j := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hBK hj₀
    have widen (s : ℝ) : B * d^s ≤ D * d^s :=
      mul_le_mul_of_nonneg_right hBD (Real.rpow_nonneg hd₀ _)
    refine ⟨d, hd, hPriceD, hEnergy.trans (mul_le_mul_of_nonneg_right hBD hd₀), ?_⟩
    rcases hBands with ⟨I, hOuter, hBand⟩ | ⟨I, hCount, hRest⟩
    · exact Or.inl ⟨I, hOuter.trans (widen _), hBand.trans (widen _)⟩
    · exact Or.inr ⟨I, hCount, hRest.trans (widen _)⟩

end QG.Scalar.Dynamics.Radiation.ShiftRows
