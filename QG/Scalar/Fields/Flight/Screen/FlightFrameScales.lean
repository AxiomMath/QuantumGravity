import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

noncomputable section

open Filter

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations

set_option autoImplicit false

open scoped Topology
open private ordinary_carriers from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdinary

theorem flight_frame_scales (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i)
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
      let K := κ i * ScalarModel.Stations.frequency N i
      let l := Real.sqrt K
      16 ≤ l ∧ (N:ℝ) ≤ l ∧ l ≤ (N:ℝ)^2 ∧ l^2 = K ∧
        ∀ r : ℕ, 1 ≤ r → M*(l⁻¹)^r ≤ ((N:ℝ)⁻¹)^r/2 := by
  have hDecay : Tendsto (fun N : ℕ => pilotDecay N (1/8)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
  have hScaled : Tendsto (fun N : ℕ => M * pilotDecay N (1/8)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul M
  filter_upwards [ordinary_carriers κ hκ, eventually_ge_atTop (16 : ℕ),
    hScaled.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with N hCarrier hN hSmall
  intro i hi K l
  have hN₀ : 0 < N := (by decide : 0 < (16 : ℕ)).trans_le hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN₀
  have hN₁₆ : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hK : 0 ≤ K := (sq_nonneg (N:ℝ)).trans (hCarrier i hi).1
  have hSq : l^2 = K := Real.sq_sqrt hK
  have hNL : (N:ℝ) ≤ l := calc
    _ = Real.sqrt ((N:ℝ)^2) := (Real.sqrt_sq hNpos.le).symm
    _ ≤ _ := Real.sqrt_le_sqrt (hCarrier i hi).1
  have hSqrt : Real.sqrt ((N:ℝ)^(9/4 : ℝ)) = pilotDecay N (-(9/8)) := by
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
  have hInv : l⁻¹ ≤ pilotDecay N (9/8) := by
    calc
      _ ≤ (pilotDecay N (-(9/8)))⁻¹ := inv_anti₀ (pilotDecay_pos hN₀ _) hLower
      _ = _ := by simp only [pilotDecay, neg_neg, Real.rpow_neg hNpos.le]
  refine ⟨hN₁₆.trans hNL, hNL, (hCarrier i hi).2, hSq, ?_⟩
  intro r hr
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hPower : pilotDecay N (r:ℝ) = ((N:ℝ)⁻¹)^r := by
    rw [pilotDecay, Real.rpow_neg hNpos.le, Real.rpow_natCast, inv_pow]
  calc
    M*(l⁻¹)^r ≤ M*(pilotDecay N (9/8))^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hNpos.le.trans hNL)) hInv r) hM
    _ = M * pilotDecay N ((9/8)*(r:ℝ)) := by rw [pilotDecay_pow]
    _ ≤ M * pilotDecay N (1/8+(r:ℝ)) :=
      mul_le_mul_of_nonneg_left (pilotDecay_antitone hN₀ (by linarith only [hr'])) hM
    _ = (M * pilotDecay N (1/8)) * pilotDecay N (r:ℝ) := by
      rw [mul_assoc, pilotDecay_mul hN₀]
    _ ≤ (1/2) * pilotDecay N (r:ℝ) :=
      mul_le_mul_of_nonneg_right hSmall.le (pilotDecay_pos hN₀ _).le
    _ = _ := by rw [hPower]; ring

end QG.Scalar.Fields
