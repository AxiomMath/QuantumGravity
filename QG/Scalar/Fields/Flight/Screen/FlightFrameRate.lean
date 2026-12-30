import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates
import QG.ScalarModel.PilotSignals

/-! Uniform rates for the high-arm launch scales. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_rate (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {M : ℝ} (hM : 1 ≤ M) :
    ∃ B ≥ (1:ℝ), ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ i : Fin 6, 2 ≤ i.val →
      let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
      1 ≤ l ∧ M*l ≤ B*pilotDecay N (-(9/8)) ∧
        M*(l⁻¹)^14 ≤ B*pilotDecay N 6 ∧ M*(l⁻¹)^16 ≤ B*pilotDecay N 6 ∧ M*l⁻¹ ≤ ε := by

  let S : ℝ := ∑ i, Real.sqrt (κ i)
  let B : ℝ := M * (1 + S)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg (κ i)
  have hMB : M ≤ B := le_mul_of_one_le_right hM₀ (le_add_of_nonneg_right hS)
  refine ⟨B, hM.trans hMB, ?_⟩
  intro ε hε
  have hLimit : Tendsto (fun N : ℕ => pilotDecay N (9/8)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9/8)).comp tendsto_natCast_atTop_atTop
  have hSmallLimit : Tendsto (fun N : ℕ => M * pilotDecay N (9/8)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLimit.const_mul M
  filter_upwards [eventually_gt_atTop (0 : ℕ), hSmallLimit.eventually_lt_const hε] with N hN hSmall
  intro i hi l
  have hN₁ : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hκ₁ : 1 ≤ Real.sqrt (κ i) := Real.one_le_sqrt.mpr (hκ i)
  have hSqrt : Real.sqrt ((N : ℝ) ^ (9/4 : ℝ)) = pilotDecay N (-(9/8)) := by
    rw [pilotDecay, Real.sqrt_eq_rpow, ← Real.rpow_mul hN₀.le]
    congr 1
    norm_num
  have hScale : l = Real.sqrt (κ i) * pilotDecay N (-(9/8)) := by
    change Real.sqrt (κ i * ScalarModel.Stations.frequency N i) = _
    rw [ScalarModel.Stations.frequency, ite_eq_right (not_lt.mpr hi),
      Real.sqrt_mul (zero_le_one.trans (hκ i)), hSqrt]
  have hGrowth : 1 ≤ pilotDecay N (-(9/8)) := by
    unfold pilotDecay
    exact Real.one_le_rpow hN₁ (by norm_num)
  have hLower : pilotDecay N (-(9/8)) ≤ l := by
    rw [hScale]
    exact le_mul_of_one_le_left (zero_le_one.trans hGrowth) hκ₁
  have hInv : l⁻¹ ≤ pilotDecay N (9/8) := by
    calc
      _ ≤ (pilotDecay N (-(9/8)))⁻¹ :=
        (inv_le_inv₀ (zero_lt_one.trans_le (hGrowth.trans hLower))
          (zero_lt_one.trans_le hGrowth)).2 hLower
      _ = _ := by simp only [pilotDecay, neg_neg, Real.rpow_neg hN₀.le]
  have hHigh : M * l ≤ B * pilotDecay N (-(9/8)) := by
    have hSi : Real.sqrt (κ i) ≤ S :=
      Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (κ j)) (Finset.mem_univ i)
    rw [hScale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hSi.trans (le_add_of_nonneg_left zero_le_one)) hM₀)
      (zero_le_one.trans hGrowth)
  have hPow (p : ℕ) (hp : (6 : ℝ) ≤ (9/8) * (p : ℝ)) :
      M * (l⁻¹)^p ≤ B * pilotDecay N 6 := by
    calc
      _ ≤ M * (pilotDecay N (9/8))^p :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans (hGrowth.trans hLower))) hInv p) hM₀
      _ = M * pilotDecay N ((9/8) * (p : ℝ)) := by rw [pilotDecay_pow]
      _ ≤ B * pilotDecay N 6 :=
        mul_le_mul hMB (pilotDecay_antitone hN hp) (pilotDecay_pos hN _).le (hM₀.trans hMB)
  exact ⟨hGrowth.trans hLower, hHigh, hPow 14 (by norm_num), hPow 16 (by norm_num),
    (mul_le_mul_of_nonneg_left hInv hM₀).trans hSmall.le⟩

end QG.Scalar.Fields
