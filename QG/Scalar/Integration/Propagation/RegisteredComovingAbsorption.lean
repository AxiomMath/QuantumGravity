import QG.Scalar.Integration.Propagation.RegisteredQuietPair
import QG.Scalar.Integration.Propagation.RegisteredComovingScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The growing quiet aperture and the inverse-radius comparison absorb
all fixed logarithmic costs of the comoving estimates. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false

private theorem scaleCost_pow_eventually_le {L q B : ℝ} (hL : 0 < L) (hq : 0 < q)
    (hB : 0 < B) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, scaleCost (R * L) ^ n ≤ B * R ^ q := by
  let A := (13 : ℝ) ^ n * (2 + L) ^ q
  have hA : 0 < A := by dsimp only [A]; positivity
  have hArg : Tendsto (fun R : ℝ => 2 + R * L) atTop atTop := by
    simpa only [id_eq, mul_comm L] using
      tendsto_atTop_add_const_left atTop 2 (tendsto_id.const_mul_atTop hL)
  have hSmall := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hq).bound (div_pos hB hA)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hArg.eventually hSmall,
    (Real.tendsto_log_atTop.comp hArg).eventually_ge_atTop (1 : ℝ)]
    with R hR hSmallR hLog
  change 1 ≤ Real.log (2 + R * L) at hLog
  have hR₀ := zero_le_one.trans hR
  have hArg₀ : 0 ≤ 2 + R * L := by positivity
  have hArg_le : 2 + R * L ≤ (2 + L) * R := by nlinarith
  have hLog₀ := zero_le_one.trans hLog
  have hCost₀ : 0 ≤ scaleCost (R * L) := by unfold scaleCost; linarith
  simp only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLog₀ n),
    Real.norm_of_nonneg (Real.rpow_nonneg hArg₀ q)] at hSmallR
  calc
    _ ≤ (13 * Real.log (2 + R * L)) ^ n :=
      pow_le_pow_left₀ hCost₀ (by unfold scaleCost; linarith) n
    _ = (13 : ℝ) ^ n * Real.log (2 + R * L) ^ n := mul_pow _ _ _
    _ ≤ (13 : ℝ) ^ n * (B / A * (2 + R * L) ^ q) :=
      mul_le_mul_of_nonneg_left hSmallR (by positivity)
    _ ≤ (13 : ℝ) ^ n * (B / A * ((2 + L) * R) ^ q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hArg₀ hArg_le hq.le) (div_nonneg hB.le hA.le)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hR₀]
      calc
        _ = (B / A * A) * R ^ q := by dsimp only [A]; ring
        _ = _ := by rw [div_mul_cancel₀ _ hA.ne']

private theorem price_mul_bound (c : Constants) (n : ℕ) {C a M t : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hM : 0 ≤ M) (ht : 1 ≤ t) :
    price c n C a (M * t) ≤ price c n C a M * t ^ (6 * n) := by
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hμ : 0 < c.mass := mass_pos
  have hℏ : 0 < c.hbar := c.quantum
  have ht₀ := zero_le_one.trans ht
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ ht (by decide)
  let A := (C * M + 2) / (c.length * (a / 2))
  let B := (1 + C * (c.length * M) + c.hbar * (c.length * M) ^ 2) / c.mass
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA' : 0 ≤ (C * (M * t) + 2) / (c.length * (a / 2)) := by positivity
  have hB' : 0 ≤ (1 + C * (c.length * (M * t)) + c.hbar * (c.length * (M * t)) ^ 2) /
      c.mass := by positivity
  have hFirst : (C * (M * t) + 2) / (c.length * (a / 2)) ≤ A * t := by
    calc
      _ ≤ ((C * M + 2) * t) / (c.length * (a / 2)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [add_mul, mul_assoc C M t]
        exact add_le_add le_rfl (le_mul_of_one_le_right (by norm_num) ht)
      _ = _ := by dsimp only [A]; ring
  have hSecond : (1 + C * (c.length * (M * t)) + c.hbar * (c.length * (M * t)) ^ 2) /
      c.mass ≤ B * t ^ 2 := by
    calc
      _ ≤ ((1 + C * (c.length * M) + c.hbar * (c.length * M) ^ 2) * t ^ 2) / c.mass := by
        apply div_le_div_of_nonneg_right _ hμ.le
        calc
          _ = 1 + (C * (c.length * M)) * t + (c.hbar * (c.length * M) ^ 2) * t ^ 2 := by ring
          _ ≤ t ^ 2 + (C * (c.length * M)) * t ^ 2 + (c.hbar * (c.length * M) ^ 2) * t ^ 2 :=
            add_le_add (add_le_add (ht.trans ht₂) (mul_le_mul_of_nonneg_left ht₂ (by positivity))) le_rfl
          _ = _ := by ring
      _ = _ := by dsimp only [B]; ring
  unfold price
  change _ ≤ (A ^ n + B ^ (3 * n)) * t ^ (6 * n)
  calc
    _ ≤ (A * t) ^ n + (B * t ^ 2) ^ (3 * n) :=
      add_le_add (pow_le_pow_left₀ hA' hFirst _) (pow_le_pow_left₀ hB' hSecond _)
    _ = A ^ n * t ^ n + B ^ (3 * n) * t ^ (6 * n) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      congr 3
      omega
    _ ≤ (A ^ n + B ^ (3 * n)) * t ^ (6 * n) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega))
        (pow_nonneg hA _)) le_rfl

/-- One eventual radius pays both the logarithmic upper aperture and the
order-`m+1` quiet-pair error after restoring the power `R^m`. -/
theorem absorb (c : Constants) (m : ℕ) {C a D M ε : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hD : 0 ≤ D) (hM : 0 ≤ M) (hε : 0 < ε) (l k : ℕ) :
    ∀ᶠ R : ℝ in atTop, let h := scaleCost (R * c.length)
      upper c (M * h ^ l) ≤ R ^ (1 / 12 : ℝ) ∧
        R ^ m * (2 * (R⁻¹ ^ (m + 1) * price c (m + 1) C a (M * h ^ l) * (D * h ^ k))) ≤ ε := by
  let U := upper c M
  let P := 2 * price c (m + 1) C a M * D
  let n := l * (6 * (m + 1)) + k
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hμ : 0 < c.mass := mass_pos
  have hU : 0 ≤ U := by dsimp only [U, upper]; positivity
  have hP : 0 ≤ P :=
    mul_nonneg (mul_nonneg (by norm_num) (price_nonneg c (m + 1) hC ha hM)) hD
  have hU₁ : 0 < 1 + U := by positivity
  have hP₁ : 0 < 1 + P := by positivity
  have hUratio : U / (1 + U) ≤ 1 := (div_le_iff₀ hU₁).mpr (by linarith)
  have hPratio : P / (1 + P) ≤ 1 := (div_le_iff₀ hP₁).mpr (by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    scaleCost_pow_eventually_le hl (show (0 : ℝ) < 1 / 12 by norm_num) (one_div_pos.mpr hU₁) l,
    scaleCost_pow_eventually_le hl one_pos (div_pos hε hP₁) n] with R hR hUpper hError
  intro h
  have hR₀ := zero_lt_one.trans_le hR
  have hh := scaleCost_one (mul_pos hR₀ hl)
  have h₀ := zero_le_one.trans hh
  constructor
  · calc
      _ = U * h ^ l := by dsimp only [U, upper]; ring
      _ ≤ U * (1 / (1 + U) * R ^ (1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hUpper hU
      _ = (U / (1 + U)) * R ^ (1 / 12 : ℝ) := by ring
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hUratio (Real.rpow_nonneg hR₀.le _)
  · have hCancel : R ^ m * R⁻¹ ^ (m + 1) = R⁻¹ := by
      rw [pow_succ, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR₀.ne'), one_mul]
    have hPrice := price_mul_bound c (m + 1) hC ha hM (one_le_pow₀ hh (n := l))
    calc
      _ = (R ^ m * R⁻¹ ^ (m + 1)) *
          (2 * price c (m + 1) C a (M * h ^ l) * (D * h ^ k)) := by ring
      _ = R⁻¹ * (2 * price c (m + 1) C a (M * h ^ l) * (D * h ^ k)) := by rw [hCancel]
      _ ≤ R⁻¹ * (2 * (price c (m + 1) C a M * (h ^ l) ^ (6 * (m + 1))) * (D * h ^ k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPrice (by norm_num)) (mul_nonneg hD (pow_nonneg h₀ _)))
          (inv_nonneg.mpr hR₀.le)
      _ = P * h ^ n / R := by dsimp only [P, n]; rw [pow_add, pow_mul]; ring
      _ ≤ P * (ε / (1 + P) * R ^ (1 : ℝ)) / R :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hError hP) hR₀.le
      _ = (P / (1 + P)) * ε := by
        rw [Real.rpow_one, ← mul_assoc, mul_div_cancel_right₀ _ hR₀.ne']
        ring
      _ ≤ ε := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPratio hε.le

end QG.Scalar.Integration.RegisteredQuiet
