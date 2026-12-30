import QG.Scalar.Measurements.Stations.Pulses.StationPulseLog
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

open QG.Canonical.StationFlags
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {α : Type} [Fintype α]

private theorem stationPulseRank_exp_sub_one (L : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hL : ‖L‖ ≤ 5/8) : (NormedSpace.exp L - 1).rank = L.rank := by
  let f (n : ℕ) := ((↑(n + 2).factorial : ℝ)⁻¹) • L ^ n
  have hTerm (n : ℕ) : ‖f n‖ ≤ (1/2:ℝ) * (5/8)^n := by
    have hFact : (2:ℝ) ≤ (↑(n + 2).factorial : ℝ) := by
      exact_mod_cast (Nat.factorial_le (show 2 ≤ n + 2 by omega) :
        (2:ℕ).factorial ≤ (n + 2).factorial)
    have hRecip : (↑(n + 2).factorial : ℝ)⁻¹ ≤ (1/2:ℝ) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hFact
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul hRecip ?_ (norm_nonneg _) (by norm_num)
    cases n with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    | succ n =>
      exact (norm_pow_le' L n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg L) hL (n + 1))
  have hGeom : HasSum (fun n : ℕ => (5/8:ℝ)^n) (1 - 5/8)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hBound : HasSum (fun n : ℕ => (1/2:ℝ) * (5/8)^n) (4/3) := by
    convert hGeom.mul_left (1/2:ℝ) using 1
    norm_num
  have hf := hBound.summable.of_norm_bounded hTerm
  let T := ∑' n, f n
  have hT : ‖T‖ ≤ (4/3:ℝ) := tsum_of_norm_bounded hBound hTerm
  have hSmall : ‖L * T‖ < 1 :=
    ((norm_mul_le L T).trans (mul_le_mul hL hT (norm_nonneg _) (by norm_num))).trans_lt
      (by norm_num)
  have hUnit : IsUnit (1 + L * T) := by
    have hNeg : ‖-(L * T)‖ < 1 := (norm_neg _).trans_lt hSmall
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hNeg
  have hFactor : NormedSpace.exp L - 1 = L * (1 + L * T) := by
    have hSum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) L).summable.sum_add_tsum_nat_add 2
    rw [(NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) L).tsum_eq] at hSum
    have hShift (n : ℕ) : ((↑(n + 2).factorial : ℝ)⁻¹) • L ^ (n + 2) =
        L * (L * f n) := by
      have hPow : L ^ (n + 2) = L * (L * L ^ n) := by
        rw [Nat.add_comm n 2, pow_add, pow_two, mul_assoc]
      rw [hPow]
      simp only [f, Matrix.mul_smul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, zero_add,
      hShift, (hf.mul_left L).tsum_mul_left L, hf.tsum_mul_left L] at hSum
    rw [← hSum, Matrix.mul_add, Matrix.mul_one]
    change 1 + L + L * (L * T) - 1 = L + L * (L * T)
    abel
  rw [hFactor]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)

/-- A logarithm with the small Cayley error bound has exactly the generator's rank. -/
theorem stationPulseRank_log_eq (K L : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (h : ‖K‖ ≤ 1/2) (hError : ‖L - K‖ ≤ ‖K‖^3)
    (hCayley : (1 - (1/2:ℝ) • K) * NormedSpace.exp L = 1 + (1/2:ℝ) • K) :
    L.rank = K.rank := by
  have hCube : ‖K‖^3 ≤ (1/2:ℝ)^3 := pow_le_pow_left₀ (norm_nonneg K) h 3
  have hL : ‖L‖ ≤ 5/8 := calc
    _ ≤ ‖L - K‖ + ‖K‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖K‖^3 + ‖K‖ := add_le_add hError le_rfl
    _ ≤ (1/2:ℝ)^3 + 1/2 := add_le_add hCube h
    _ = _ := by norm_num
  let X := (1/2:ℝ) • K
  have hX : ‖X‖ < 1 := by
    dsimp only [X]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  have hFact : (1 - X) * (NormedSpace.exp L - 1) = K := by
    have hHalf : X + X = K := by
      dsimp only [X]
      rw [← add_smul]
      norm_num
    rw [Matrix.mul_sub, Matrix.mul_one, show (1 - X) * NormedSpace.exp L = 1 + X from hCayley,
      ← hHalf]
    abel
  calc
    _ = (NormedSpace.exp L - 1).rank := (stationPulseRank_exp_sub_one L hL).symm
    _ = ((1 - X) * (NormedSpace.exp L - 1)).rank :=
      (Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hX))).symm
    _ = _ := congrArg (fun B : Matrix (AxisIndex α) (AxisIndex α) ℝ => B.rank) hFact

theorem stationPulseRank_log (K : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hK : symplecticAdjoint K = -K) (h : ‖K‖ ≤ 1/2) :
    ∃ L : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      symplecticAdjoint L = -L ∧ ‖L - K‖ ≤ ‖K‖^3 ∧
      (1 - (1/2:ℝ) • K) * NormedSpace.exp L = 1 + (1/2:ℝ) • K ∧ L.rank ≤ K.rank := by
  obtain ⟨L, hL, hError, hCayley⟩ := stationPulseLog K hK h
  exact ⟨L, hL, hError, hCayley, (stationPulseRank_log_eq K L h hError hCayley).le⟩

end QG.Scalar.Measurements.Stations
