import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Measurements.Area.Traces.Approx
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Canonical.CarrierLabels

/-! A label's physical norm and higher energy control its lower energy. -/

open MeasureTheory Set QG.ScalarModel QG.Boson
open QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardLowerEnergy (c : Constants) {j J : ℕ} (hj : j ≤ J)
    {S L D : ℝ} (hS : 1 ≤ S) {w : Label}
    (size : normAmp (amplitude c.hbar w) ≤ D)
    (price : xNorm J (energyData c w) ≤ L * S^(J+1)) :
    xNorm j (energyData c w) ≤ (Real.sqrt c.hbar * D + L) * S^(j+1) := by
  let f := amplitude c.hbar w
  let E := energyData c w
  let lowSet := {k : Space3 | bracket k ≤ S}
  let weight (k : Space3) := bracket k ^ j * Real.sqrt (c.hbar * ‖k‖)
  let lo := lowSet.indicator weight
  let hi := lowSetᶜ.indicator (fun k => bracket k ^ j)
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hb (k : Space3) : 0 ≤ bracket k := Real.sqrt_nonneg _
  have hBracket : Measurable bracket := by unfold bracket; fun_prop
  have hLowSet : MeasurableSet lowSet := measurableSet_le hBracket measurable_const
  have hWeight : Measurable weight := by unfold weight bracket; fun_prop
  have hf : Amplitude f := amplitude_valid c.quantum w
  have hZero : xWeight 0 f = f := by
    funext k
    simp [xWeight, weightedAmp]
  have hfX : X 0 f := by simpa only [X, hZero] using hf
  have hEX : X J E := QG.Canonical.CarrierLabels.smoothLabels c w J
  have hSqrt : 0 ≤ Real.sqrt c.hbar := Real.sqrt_nonneg _
  have hLow (k : Space3) : |lo k| ≤ (Real.sqrt c.hbar * S^(j+1)) * bracket k ^ 0 := by
    change |lowSet.indicator weight k| ≤ _
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ lowSet
    · have hRoot : Real.sqrt ‖k‖ ≤ bracket k :=
        Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (‖k‖ - 1/2)])
      have hEnergyRoot : Real.sqrt (c.hbar * ‖k‖) ≤ Real.sqrt c.hbar * bracket k := by
        rw [Real.sqrt_mul c.quantum.le]
        exact mul_le_mul_of_nonneg_left hRoot hSqrt
      have hWeightNonneg : 0 ≤ weight k := mul_nonneg (pow_nonneg (hb k) _) (Real.sqrt_nonneg _)
      rw [indicator_of_mem hk, abs_of_nonneg hWeightNonneg]
      calc
        weight k ≤ bracket k ^ j * (Real.sqrt c.hbar * bracket k) :=
          mul_le_mul_of_nonneg_left hEnergyRoot (pow_nonneg (hb k) _)
        _ = Real.sqrt c.hbar * bracket k ^ (j+1) := by rw [pow_succ]; ring
        _ ≤ Real.sqrt c.hbar * S^(j+1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb k) hk _) hSqrt
    · rw [indicator_of_notMem hk, abs_zero]
      exact mul_nonneg hSqrt (pow_nonneg hSpos.le _)
  have hOrder : j + (J-j) = J := Nat.add_sub_of_le hj
  have hHigh (k : Space3) : |hi k| ≤ (S^(J-j))⁻¹ * bracket k ^ J := by
    change |lowSetᶜ.indicator (fun k => bracket k ^ j) k| ≤ _
    by_cases hk : k ∈ lowSet
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hk), abs_zero]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hSpos.le _)) (pow_nonneg (hb k) _)
    · have hSk : S ≤ bracket k := le_of_not_ge hk
      have hk' : k ∈ lowSetᶜ := hk
      rw [indicator_of_mem hk', abs_of_nonneg (pow_nonneg (hb k) _),
        ← div_eq_inv_mul, le_div_iff₀ (pow_pos hSpos _)]
      calc
        bracket k ^ j * S^(J-j) ≤ bracket k ^ j * bracket k ^ (J-j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSpos.le hSk _) (pow_nonneg (hb k) _)
        _ = bracket k ^ J := by rw [← pow_add, hOrder]
  obtain ⟨hl, hlNorm⟩ := weighted_amplitude_of_X hfX (hWeight.indicator hLowSet) hLow
  obtain ⟨hh, hhNorm⟩ :=
    weighted_amplitude_of_X hEX ((hBracket.pow_const j).indicator hLowSet.compl) hHigh
  rw [xNorm, hZero] at hlNorm
  have hSplit : xWeight j E = weightedAmp f lo + weightedAmp E hi := by
    funext k
    by_cases hk : k ∈ lowSet <;>
      simp [xWeight, E, f, energyData, toEnergy, weightedAmp, lo, hi, weight, hk, smul_smul]
  have hOrderSucc : (j+1) + (J-j) = J+1 := by omega
  have hHighPrice : (S^(J-j))⁻¹ * (L * S^(J+1)) = L * S^(j+1) := by
    rw [← hOrderSucc, pow_add]
    calc
      _ = (S^(J-j))⁻¹ * S^(J-j) * (L * S^(j+1)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hSpos.ne'), one_mul]
  change normAmp (xWeight j E) ≤ _
  rw [hSplit, ← ampLp_norm (amplitude_add hl hh), ampLp_add hl hh]
  refine (norm_add_le _ _).trans ?_
  rw [ampLp_norm hl, ampLp_norm hh]
  calc
    _ ≤ (Real.sqrt c.hbar * S^(j+1)) * D + (S^(J-j))⁻¹ * (L * S^(J+1)) :=
      add_le_add
        (hlNorm.trans (mul_le_mul_of_nonneg_left size (mul_nonneg hSqrt (pow_nonneg hSpos.le _))))
        (hhNorm.trans (mul_le_mul_of_nonneg_left price (inv_nonneg.mpr (pow_nonneg hSpos.le _))))
    _ = (Real.sqrt c.hbar * D + L) * S^(j+1) := by rw [hHighPrice]; ring

end QG.Scalar.Measurements.Stations
