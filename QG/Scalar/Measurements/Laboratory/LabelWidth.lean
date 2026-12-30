import QG.Scalar.Measurements.Laboratory.LabelSeparation
import QG.Canonical.RadialDelay
import QG.Scalar.Laboratory.Controls.HighPackets
import QG.Scalar.Laboratory.Controls.ScoreScale

/-! Width and count bounds for the high labels on the radial upper mesh. -/

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open private carrier_atTop from QG.Scalar.Laboratory.Controls.HighPackets

set_option autoImplicit false

open private labelCarrier_pow from QG.Scalar.Measurements.Laboratory.LabelSeparation

/-- At sufficiently high mass, every eligible upper cell has width at most
a quarter of the inverse exponential of the physical scale. -/
theorem eventually_labelWidth (M : Canonical.RadialDelay.UpperMesh) :
    ∀ᶠ j : ℕ in atTop, ∀ l, baseMass j / 2 ≤ M.edge (l + 1) →
      M.edge (l + 1) - M.edge l ≤ Real.exp (-physicalS j) / 4 := by
  obtain ⟨N, hFine⟩ := eventually_atTop.mp M.fineWidth
  filter_upwards [carrier_atTop.eventually_ge_atTop (M.edge N + 1)] with j hj
  intro l hl
  have hCarrier : 1 ≤ carrier j := QG.Scalar.Laboratory.one_le_carrier j
  have hMass : carrier j ≤ baseMass j / 2 := by
    unfold baseMass
    linarith only [hCarrier]
  have hEdge : carrier j ≤ M.edge (l + 1) := hMass.trans hl
  have hIndex : N ≤ l := by
    by_contra! h
    have hOrder : M.edge (l + 1) ≤ M.edge N :=
      M.ordered.monotone (Nat.succ_le_of_lt h)
    linarith only [hj, hEdge, hOrder]
  let a := 1 + M.edge (l + 1)
  have ha : carrier j ≤ a := by
    dsimp [a]
    linarith only [hEdge]
  have haThree : 3 ≤ a := by
    dsimp [a]
    unfold baseMass at hl
    linarith only [hl, hCarrier]
  have hPow : (j : ℝ) + 2 ≤ a ^ (501 : ℕ) := by
    have hjPow : (j : ℝ) ≤ a ^ (500 : ℕ) := by
      calc
        (j : ℝ) ≤ carrier j ^ (500 : ℕ) := by
          rw [labelCarrier_pow]
          exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
        _ ≤ a ^ (500 : ℕ) := pow_le_pow_left₀ (zero_le_one.trans hCarrier) ha _
    have haPow : 1 ≤ a ^ (500 : ℕ) := one_le_pow₀ (hCarrier.trans ha)
    calc
      (j : ℝ) + 2 ≤ a ^ (500 : ℕ) + 2 * a ^ (500 : ℕ) := by
        apply add_le_add hjPow
        simpa only [mul_one] using mul_le_mul_of_nonneg_left haPow (by norm_num : (0 : ℝ) ≤ 2)
      _ = a ^ (500 : ℕ) * 3 := by
        rw [show (3 : ℝ) = 1 + 2 by norm_num, mul_add, mul_one, mul_comm _ (2 : ℝ)]
      _ ≤ a ^ (501 : ℕ) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left haThree (zero_le_one.trans haPow)
  have hExpOne : 2 ≤ Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact Real.add_one_le_exp 1
  have hExpTwo : 4 ≤ Real.exp 2 := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul hExpOne hExpOne (by norm_num) (by positivity)
      _ = Real.exp 2 := by rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num]
  have hScale : physicalS j ≤ Real.exp (j : ℝ) := by
    simpa only [physicalS, ← Real.exp_nat_mul, mul_one] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hExpOne j)
  have hScaleOne : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  have hExp : physicalS j + 2 ≤ Real.exp (a ^ (501 : ℕ)) := by
    calc
      physicalS j + 2 ≤ Real.exp (j : ℝ) * 4 := by linarith only [hScale, hScaleOne]
      _ ≤ Real.exp ((j : ℝ) + 2) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left hExpTwo (Real.exp_nonneg _)
      _ ≤ Real.exp (a ^ (501 : ℕ)) := Real.exp_le_exp.mpr hPow
  calc
    _ ≤ Real.exp (-Real.exp (a ^ (501 : ℕ))) := hFine l hIndex
    _ ≤ Real.exp (-physicalS j - 2) := Real.exp_le_exp.mpr (by linarith only [hExp])
    _ ≤ Real.exp (-physicalS j) / 4 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg 2, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by norm_num) hExpTwo) (Real.exp_nonneg _)

/-- The forty distinguished labels together with the quadratic count fit
within the polynomial mass budget at every index. -/
theorem labelCount (j : ℕ) :
    40 + (j : ℝ)^2 ≤ (1 + baseMass j)^1000 := by
  have hCarrier : 1 ≤ carrier j := QG.Scalar.Laboratory.one_le_carrier j
  have hJ : (j : ℝ) ≤ carrier j ^ (500 : ℕ) := by
    rw [labelCarrier_pow]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hJSq : (j : ℝ)^2 ≤ carrier j ^ (1000 : ℕ) := by
    rw [show (1000 : ℕ) = 500 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg j) hJ _
  have hPower : 1 ≤ carrier j ^ (1000 : ℕ) := one_le_pow₀ hCarrier
  have hConstant : 41 ≤ (2 : ℝ) ^ (1000 : ℕ) := by
    calc
      (41 : ℝ) ≤ 2 ^ (6 : ℕ) := by norm_num
      _ ≤ 2 ^ (1000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
  calc
    40 + (j : ℝ)^2 ≤ 41 * carrier j ^ (1000 : ℕ) := by linarith only [hJSq, hPower]
    _ ≤ (2 * carrier j) ^ (1000 : ℕ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hConstant (zero_le_one.trans hPower)
    _ ≤ (1 + baseMass j)^1000 := by
      apply pow_le_pow_left₀ (by positivity)
      unfold baseMass
      linarith only [hCarrier]

end QG.Scalar.Measurements.Laboratory
