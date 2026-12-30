import QG.Scalar.Fields.Flight.Ward.FlightFrameWardSymbol
import QG.Geometry.Constraints.Gauge

/-! Polynomial degree bounds for the scalar coefficients of the Ward modes. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

theorem flight_frame_ward_modes (c : Constants) {ι : Type} {U : Set QuotientPoint} :
    FlightFrameWardSymbol ι U (fun _ j _ => angular j) ∧
    FlightFrameWardSymbol ι U (fun _ j _ => (angular j)⁻¹) ∧
    FlightFrameWardSymbol ι U (fun _ j _ => (angular j - 2)⁻¹) ∧
    FlightFrameWardSymbol ι U (fun _ j _ => polarA c (angular j)) ∧
    FlightFrameWardSymbol ι U (fun _ j _ => (polarA c (angular j))⁻¹) ∧
    FlightFrameWardSymbol ι U (fun _ j _ => Real.sqrt (angular j / (angular j - 2))) ∧
    (∀ j : ModeIndex, 2 ≤ j.degree → 6 ≤ angular j) := by
  have hSix (j : ModeIndex) (hj : 2 ≤ j.degree) : 6 ≤ angular j := by
    have hDegree : (2:ℝ) ≤ j.degree := by exact_mod_cast hj
    calc
      6 = (2:ℝ)*3 := by norm_num
      _ ≤ (j.degree:ℝ)*((j.degree:ℝ)+1) :=
        mul_le_mul hDegree (by linarith only [hDegree]) (by norm_num) (by positivity)
      _ = _ := rfl
  have hCases (j : ModeIndex) : angular j = 0 ∨ angular j = 2 ∨ 6 ≤ angular j := by
    by_cases h0 : j.degree = 0
    · exact Or.inl (by simp [angular, h0])
    by_cases h1 : j.degree = 1
    · exact Or.inr (Or.inl (by norm_num [angular, h1]))
    exact Or.inr (Or.inr (hSix j (by omega)))
  have hNonneg (j : ModeIndex) : 0 ≤ angular j := by
    unfold angular
    positivity
  have hUpper (j : ModeIndex) : angular j ≤ (1+(j.degree:ℝ))^2 := by
    unfold angular
    nlinarith only [(Nat.cast_nonneg j.degree : (0:ℝ) ≤ j.degree)]
  have hPolarNonneg (j : ModeIndex) : 0 ≤ polarA c (angular j) := Real.sqrt_nonneg _
  have hGamma := QG.Geometry.gamma_pos c
  let A := Real.sqrt c.gamma⁻¹
  have hA : 0 < A := Real.sqrt_pos.mpr (inv_pos.mpr hGamma)
  refine ⟨.mode angular 2 zero_le_one ?_, .mode (fun j => (angular j)⁻¹) 0 zero_le_one ?_,
    .mode (fun j => (angular j-2)⁻¹) 0 zero_le_one ?_,
    .mode (fun j => polarA c (angular j)) 2 hA.le ?_,
    .mode (fun j => (polarA c (angular j))⁻¹) 0 (inv_nonneg.mpr hA.le) ?_,
    .mode (fun j => Real.sqrt (angular j/(angular j-2))) 0 (by norm_num : (0:ℝ) ≤ 2) ?_, hSix⟩
  · intro j
    simpa only [abs_of_nonneg (hNonneg j), one_mul] using hUpper j
  · intro j
    rw [pow_zero, mul_one, abs_of_nonneg (inv_nonneg.mpr (hNonneg j))]
    rcases hCases j with h0 | h1 | hHigh
    · norm_num [h0]
    · norm_num [h1]
    · exact inv_le_one_of_one_le₀ (by linarith only [hHigh])
  · intro j
    rw [pow_zero, mul_one]
    rcases hCases j with h0 | h1 | hHigh
    · norm_num [h0]
    · norm_num [h1]
    · have hDen : 1 ≤ angular j - 2 := by linarith only [hHigh]
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hDen))]
      exact inv_le_one_of_one_le₀ hDen
  · intro j
    rw [abs_of_nonneg (hPolarNonneg j)]
    unfold polarA
    calc
      _ ≤ Real.sqrt ((angular j)^2 / c.gamma) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (by nlinarith only [hNonneg j]) hGamma.le)
      _ = A * angular j := by
        rw [div_eq_mul_inv, mul_comm, Real.sqrt_mul (inv_nonneg.mpr hGamma.le),
          Real.sqrt_sq (hNonneg j)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hUpper j) hA.le
  · intro j
    rw [pow_zero, mul_one, abs_of_nonneg (inv_nonneg.mpr (hPolarNonneg j))]
    rcases hCases j with h0 | h1 | hHigh
    · simpa [polarA, h0] using inv_nonneg.mpr hA.le
    · simpa [polarA, h1] using inv_nonneg.mpr hA.le
    · have hLower : A ≤ polarA c (angular j) := by
        dsimp only [A, polarA]
        apply Real.sqrt_le_sqrt
        rw [← one_div]
        apply div_le_div_of_nonneg_right _ hGamma.le
        nlinarith only [hHigh, sq_nonneg (angular j - 6)]
      exact (inv_le_inv₀ (hA.trans_le hLower) hA).2 hLower
  · intro j
    rw [pow_zero, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases hCases j with h0 | h1 | hHigh
    · norm_num [h0]
    · norm_num [h1]
    · apply Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      apply (div_le_iff₀ (by linarith only [hHigh] : 0 < angular j - 2)).2
      linarith only [hHigh]

end QG.Scalar.Fields
