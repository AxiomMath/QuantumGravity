import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates
import QG.ScalarModel.PilotSignals

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_limit (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
      let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
      16 ≤ l ∧ pilotDecay N (-(9/8)) ≤ l ∧ M*(Real.sqrt l)⁻¹ ≤ ε ∧
      M*(l⁻¹)^8 ≤ ((N:ℝ)⁻¹)^8/2 := by

  intro ε hε
  have hScaledDecay (α : ℝ) (hα : 0 < α) :
      Tendsto (fun N : ℕ => M * pilotDecay N α) atTop (𝓝 0) := by
    have hDecay : Tendsto (fun N : ℕ => pilotDecay N α) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hDecay.const_mul M
  filter_upwards [eventually_ge_atTop (16 : ℕ),
    (hScaledDecay (1 / 2) (by norm_num)).eventually_lt_const hε,
    (hScaledDecay 1 (by norm_num)).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with N hN hAperture hEnergy
  intro i hi l
  have hN₀ : 0 < N := (by decide : 0 < (16 : ℕ)).trans_le hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN₀
  have hN₁ : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN₀
  have hN₁₆ : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hSqrt : Real.sqrt ((N : ℝ) ^ (9/4 : ℝ)) = pilotDecay N (-(9/8)) := by
    rw [pilotDecay, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  have hScale : l = Real.sqrt (κ i) * pilotDecay N (-(9/8)) := by
    change Real.sqrt (κ i * ScalarModel.Stations.frequency N i) = _
    rw [ScalarModel.Stations.frequency, ite_eq_right (not_lt.mpr hi),
      Real.sqrt_mul (zero_le_one.trans (hκ i)), hSqrt]
  have hLower : pilotDecay N (-(9/8)) ≤ l := by
    rw [hScale]
    exact le_mul_of_one_le_left (pilotDecay_pos hN₀ _).le (Real.one_le_sqrt.mpr (hκ i))
  have hGrowth : (N : ℝ) ≤ pilotDecay N (-(9/8)) := by
    simpa only [pilotDecay, neg_neg, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (1 : ℝ) ≤ 9 / 8)
  have hNL := hGrowth.trans hLower
  have hl₀ := hNpos.trans_le hNL
  have hApertureInv : (Real.sqrt l)⁻¹ ≤ pilotDecay N (1 / 2) := by
    calc
      _ ≤ (Real.sqrt (N : ℝ))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 hNpos) (Real.sqrt_le_sqrt hNL)
      _ = _ := by rw [pilotDecay, Real.sqrt_eq_rpow, Real.rpow_neg hNpos.le]
  have hInv : l⁻¹ ≤ pilotDecay N (9 / 8) := by
    calc
      _ ≤ (pilotDecay N (-(9/8)))⁻¹ := inv_anti₀ (pilotDecay_pos hN₀ _) hLower
      _ = _ := by simp only [pilotDecay, neg_neg, Real.rpow_neg hNpos.le]
  have hEight : pilotDecay N 8 = ((N : ℝ)⁻¹)^8 := by
    rw [pilotDecay, Real.rpow_neg hNpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← inv_pow]
  refine ⟨hN₁₆.trans hNL, hLower, (mul_le_mul_of_nonneg_left hApertureInv hM).trans hAperture.le, ?_⟩
  calc
    M * (l⁻¹)^8 ≤ M * (pilotDecay N (9 / 8))^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hl₀.le) hInv 8) hM
    _ = M * pilotDecay N 9 := by norm_num [pilotDecay_pow]
    _ = (M * pilotDecay N 1) * pilotDecay N 8 := by
      norm_num [mul_assoc, pilotDecay_mul hN₀]
    _ ≤ (1 / 2) * pilotDecay N 8 := mul_le_mul_of_nonneg_right hEnergy.le (pilotDecay_pos hN₀ _).le
    _ = _ := by rw [hEight]; ring

end QG.Scalar.Fields
