import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! An admissible coarse transfer length with an arbitrarily small polynomial tail. -/

open Filter
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The integer part of the square-root transfer budget leaves a geometric
tail smaller than any prescribed inverse power of the block energy. -/
theorem newton_block_rate {K M : ℝ} (hK : 0 < K) (hM : 0 < M) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∃ n : ℕ,
      (n : ℝ) * (2 * (K * Real.sqrt b)) ≤ b / 6 ∧
      M * (2 / 3 : ℝ) ^ n ≤ (b ^ m)⁻¹ := by
  let n (b : ℝ) := ⌊Real.sqrt b / (12 * K)⌋₊
  let A := M * (24 * K) ^ (2 * m)
  have hDen : 0 < 12 * K := by positivity
  have hTop : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.atTop_div_const hDen)
  have hDecay : Tendsto (fun j : ℕ => A * ((j : ℝ) ^ (2 * m) * (2 / 3 : ℝ) ^ j))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (2 * m)
        (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).const_mul A
  filter_upwards [eventually_gt_atTop (0 : ℝ), hTop.eventually (eventually_ge_atTop (1 : ℕ)),
    (hDecay.comp hTop).eventually (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with b hb hn hSmall
  refine ⟨n b, ?_, ?_⟩
  · have hFloor : (n b : ℝ) ≤ Real.sqrt b / (12 * K) :=
      Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hDen.le)
    calc
      _ ≤ (Real.sqrt b / (12 * K)) * (2 * (K * Real.sqrt b)) :=
        mul_le_mul_of_nonneg_right hFloor (by positivity)
      _ = Real.sqrt b ^ 2 / 6 := by
        field_simp [hK.ne']
        ring
      _ = _ := by rw [Real.sq_sqrt hb.le]
  · have hFloor := (div_lt_iff₀ hDen).1 (Nat.lt_floor_add_one (Real.sqrt b / (12 * K)))
    change Real.sqrt b < ((n b : ℝ) + 1) * (12 * K) at hFloor
    have hnReal : 1 ≤ (n b : ℝ) := by exact_mod_cast hn
    have hSqrt : Real.sqrt b ≤ (24 * K) * (n b : ℝ) := by
      calc
        _ ≤ ((n b : ℝ) + 1) * (12 * K) := hFloor.le
        _ ≤ (2 * (n b : ℝ)) * (12 * K) :=
          mul_le_mul_of_nonneg_right (by linarith only [hnReal]) hDen.le
        _ = _ := by ring
    have hPoly : b ^ m ≤ (24 * K) ^ (2 * m) * (n b : ℝ) ^ (2 * m) := by
      calc
        b ^ m = Real.sqrt b ^ (2 * m) := by rw [pow_mul, Real.sq_sqrt hb.le]
        _ ≤ ((24 * K) * (n b : ℝ)) ^ (2 * m) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt _
        _ = _ := mul_pow _ _ _
    rw [← one_div, le_div_iff₀ (pow_pos hb _)]
    calc
      M * (2 / 3 : ℝ) ^ n b * b ^ m ≤
          M * (2 / 3 : ℝ) ^ n b * ((24 * K) ^ (2 * m) * (n b : ℝ) ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left hPoly (by positivity)
      _ = A * ((n b : ℝ) ^ (2 * m) * (2 / 3 : ℝ) ^ n b) := by
        dsimp only [A]
        ring
      _ ≤ 1 := hSmall.le

end QG.Scalar.Fields
