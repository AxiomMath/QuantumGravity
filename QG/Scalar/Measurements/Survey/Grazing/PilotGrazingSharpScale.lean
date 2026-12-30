import QG.ScalarModel.PilotSignals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The common sharp comparison scale at the four grazing sites. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG

set_option autoImplicit false

/-- The scheduled frequencies share a scale that absorbs fixed ninth-order error constants. -/
theorem pilotGrazingSharpScale (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ B ≥ (1:ℝ), ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
    ∀ L : ℝ, ∀ᶠ N : ℕ in atTop, 1 ≤ t N ∧ (N:ℝ) = (t N)^32 ∧
      3*((N:ℝ)⁻¹)^10 ≤ ((N:ℝ)⁻¹)^9 ∧
      ∀ i : Fin 6, 2 ≤ i.val →
        let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
        (t N)^36 ≤ l ∧ l ≤ B*(t N)^36 ∧ L*(l⁻¹)^9 ≤ ((N:ℝ)⁻¹)^10 := by
  let B : ℝ := 1 + ∑ i : Fin 6, Real.sqrt (κ i)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have hκB (i : Fin 6) : Real.sqrt (κ i) ≤ B :=
    (Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (κ j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let t (N : ℕ) := (N:ℝ)^(1/32:ℝ)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).comp tendsto_natCast_atTop_atTop
  refine ⟨B, hB, t, ht, fun L => ?_⟩
  filter_upwards [ht.eventually_ge_atTop (max 1 L), eventually_ge_atTop (3 : ℕ)]
    with N htL hN
  have ht₁ : 1 ≤ t N := (le_max_left _ _).trans htL
  have ht₀ : 0 < t N := zero_lt_one.trans_le ht₁
  have hN₃ : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN₀ : 0 < (N:ℝ) := (by norm_num : (0:ℝ) < 3).trans_le hN₃
  have hPower : (N:ℝ) = (t N)^32 := by
    dsimp only [t]
    rw [← Real.rpow_mul_natCast hN₀.le, show (1/32:ℝ)*(32:ℕ) = 1 by norm_num, Real.rpow_one]
  have hThree : 3*((N:ℝ)⁻¹)^10 ≤ ((N:ℝ)⁻¹)^9 := by
    have h : 3 * (N:ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hN₀]
      exact hN₃
    rw [show (10 : ℕ) = 9+1 by decide, pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) h
  refine ⟨ht₁, hPower, hThree, ?_⟩
  intro i hi l
  have hl : l = Real.sqrt (κ i) * (t N)^36 := by
    have hFreq : ScalarModel.Stations.frequency N i = (N:ℝ)^(9/4:ℝ) := ite_eq_right (not_lt.mpr hi)
    change Real.sqrt (κ i * ScalarModel.Stations.frequency N i) = _
    rw [hFreq, Real.sqrt_mul (zero_le_one.trans (hκ i)), Real.sqrt_eq_rpow ((N:ℝ)^(9/4:ℝ)),
      ← Real.rpow_mul hN₀.le]
    dsimp only [t]
    rw [← Real.rpow_mul_natCast hN₀.le]
    norm_num
  have hLo : (t N)^36 ≤ l := by
    rw [hl]
    exact le_mul_of_one_le_left (pow_nonneg ht₀.le _) (Real.one_le_sqrt.mpr (hκ i))
  have hHi : l ≤ B*(t N)^36 := by
    rw [hl]
    exact mul_le_mul_of_nonneg_right (hκB i) (pow_nonneg ht₀.le _)
  refine ⟨hLo, hHi, ?_⟩
  have hL : L ≤ (t N)^4 := by
    calc
      _ ≤ t N := (le_max_right _ _).trans htL
      _ = (t N)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ ht₁ (by decide)
  have hInv : (l⁻¹)^9 ≤ (((t N)^36)⁻¹)^9 := by
    have hPos : 0 < (t N)^36 := pow_pos ht₀ _
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hPos.trans_le hLo).le) (inv_anti₀ hPos hLo) _
  calc
    _ ≤ (t N)^4 * (l⁻¹)^9 := mul_le_mul_of_nonneg_right hL
      (pow_nonneg (inv_nonneg.mpr ((pow_pos ht₀ 36).trans_le hLo).le) _)
    _ ≤ (t N)^4 * (((t N)^36)⁻¹)^9 := mul_le_mul_of_nonneg_left hInv (pow_nonneg ht₀.le _)
    _ = _ := by
      rw [hPower, ← inv_pow (t N) 36, ← pow_mul, ← inv_pow (t N) 32, ← pow_mul,
        show 36*9 = 320+4 by decide, show 32*10 = 320 by decide, pow_add, mul_left_comm,
        ← mul_pow, mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]

end QG.Scalar.Measurements.Stations
