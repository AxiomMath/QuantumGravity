import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries

/-! Summation of the separated time-frequency and angular contribution. -/

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private summable_inverse_degree_four from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy

set_option autoImplicit false

/-- The separated kernel pays nine powers of the scale before squaring.
The remaining degree and integer-frequency factors are square summable. -/
theorem stationWaveSeparated :
    ∃ C > (0:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] {H A : ℝ}, 1 ≤ H → 0 ≤ A →
    ∀ (S : Finset (ModeIndex × ℤ)) (y : ModeIndex × ℤ → E) (r : ModeIndex × ℤ → ℝ),
      (∀ i ∈ S, ‖y i‖ ≤ A * r i / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) →
      ‖∑ i ∈ S, y i‖^2 ≤ C * A^2 / H^18 * ∑ i ∈ S, (r i)^2 / (1+(i.1.degree:ℝ)) := by
  let D (m : ModeIndex) : ℝ := 1+(m.degree:ℝ)
  let K (n : ℤ) : ℝ := 1+|(n:ℝ)|
  have hD (m : ModeIndex) : 1 ≤ D m := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hDpos (m : ModeIndex) : 0 < D m := zero_lt_one.trans_le (hD m)
  have hKpos (n : ℤ) : 0 < K n := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  let w (i : ModeIndex × ℤ) : ℝ := (D i.1 ^ 2)⁻¹ * (K i.2)⁻¹
  have hNat : Summable (fun n : ℕ => ((1+(n:ℝ))^2)⁻¹) := by
    simpa [Nat.cast_add, add_comm] using
      (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide))
  have hKsum : Summable (fun n : ℤ => (K n ^ 2)⁻¹) := by
    apply Summable.of_nat_of_neg
    · simpa [K] using hNat
    · simpa [K] using hNat
  have hDsum : Summable (fun m : ModeIndex => (D m ^ 4)⁻¹) := by
    simpa only [D, add_comm] using summable_inverse_degree_four
  have hWsum : Summable (fun i => (w i)^2) := by
    simpa only [w, mul_pow, inv_pow, ← pow_mul] using
      hDsum.mul_of_nonneg hKsum (fun m => by positivity) (fun n => by positivity)
  let C := 1 + ∑' i, (w i)^2
  have hSumNonneg : 0 ≤ ∑' i, (w i)^2 := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨C, add_pos_of_pos_of_nonneg zero_lt_one hSumNonneg, ?_⟩
  intro E _ H A hH hA S y r hy
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  let a (i : ModeIndex × ℤ) : ℝ := |r i| / Real.sqrt (D i.1)
  have hSquare (i : ModeIndex × ℤ) : a i ^ 2 = (r i)^2 / D i.1 := by
    simp only [a, div_pow, sq_abs, Real.sq_sqrt (hDpos i.1).le]
  have hPoint (i : ModeIndex × ℤ) (hi : i ∈ S) : ‖y i‖ ≤ (A / H^9) * (a i * w i) := by
    let T := 1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|
    have hHT : H ≤ T := by
      dsimp only [T]
      linarith only [Nat.cast_nonneg (α := ℝ) i.1.degree, abs_nonneg (i.2:ℝ)]
    have hDT : D i.1 ≤ T := by
      dsimp only [T, D]
      linarith only [hH, abs_nonneg (i.2:ℝ)]
    have hKT : K i.2 ≤ T := by
      dsimp only [T, K]
      linarith only [hH, Nat.cast_nonneg (α := ℝ) i.1.degree]
    have hTpos : 0 < T := hHpos.trans_le hHT
    have hSqrt : 0 < Real.sqrt (D i.1) := Real.sqrt_pos.2 (hDpos i.1)
    have hDenom : H^9 * (Real.sqrt (D i.1) * (D i.1 ^ 2 * K i.2)) ≤ T^13 := by
      calc
        _ ≤ H^9 * (D i.1 * (D i.1 ^ 2 * K i.2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.2 (Or.inr (hD i.1)))
              (mul_nonneg (sq_nonneg _) (hKpos i.2).le)) (pow_nonneg hHpos.le _)
        _ = H^9 * D i.1 ^ 3 * K i.2 := by
          rw [show D i.1 ^ 3 = D i.1 * D i.1 ^ 2 from pow_succ' _ _]
          ac_rfl
        _ ≤ T^9 * T^3 * T :=
          mul_le_mul
            (mul_le_mul (pow_le_pow_left₀ hHpos.le hHT _) (pow_le_pow_left₀ (hDpos i.1).le hDT _)
              (pow_nonneg (hDpos i.1).le _) (pow_nonneg hTpos.le _)) hKT
            (hKpos i.2).le (mul_nonneg (pow_nonneg hTpos.le _) (pow_nonneg hTpos.le _))
        _ = _ := by rw [← pow_add, ← pow_succ]
    calc
      ‖y i‖ ≤ A * r i / T^13 := hy i hi
      _ ≤ A * |r i| / T^13 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hA) (pow_nonneg hTpos.le _)
      _ ≤ A * |r i| / (H^9 * (Real.sqrt (D i.1) * (D i.1 ^ 2 * K i.2))) :=
        div_le_div_of_nonneg_left (mul_nonneg hA (abs_nonneg _))
          (mul_pos (pow_pos hHpos _) (mul_pos hSqrt (mul_pos (pow_pos (hDpos i.1) _) (hKpos i.2)))) hDenom
      _ = _ := by
        simp only [a, w, div_eq_mul_inv, mul_inv_rev]
        ring
  have hNorm : ‖∑ i ∈ S, y i‖ ≤ (A / H^9) * ∑ i ∈ S, a i * w i := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hPoint)
  have hWbound : (∑ i ∈ S, w i ^ 2) ≤ C :=
    (hWsum.sum_le_tsum S (fun i _ => sq_nonneg (w i))).trans (le_add_of_nonneg_left zero_le_one)
  have hEnergy : (∑ i ∈ S, a i ^ 2) = ∑ i ∈ S, (r i)^2 / D i.1 :=
    Finset.sum_congr rfl (fun i _ => hSquare i)
  have hFactor : 0 ≤ A^2 / H^18 := div_nonneg (sq_nonneg _) (pow_nonneg hHpos.le _)
  calc
    _ ≤ ((A / H^9) * ∑ i ∈ S, a i * w i)^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = (A^2 / H^18) * (∑ i ∈ S, a i * w i)^2 := by rw [mul_pow, div_pow, ← pow_mul]
    _ ≤ (A^2 / H^18) * ((∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, w i ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq S a w) hFactor
    _ ≤ (A^2 / H^18) * ((∑ i ∈ S, a i ^ 2) * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWbound (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        hFactor
    _ = _ := by
      rw [hEnergy]
      change _ = C * A^2 / H^18 * ∑ i ∈ S, (r i)^2 / D i.1
      simp only [div_eq_mul_inv]
      ac_rfl

end QG.Scalar.Measurements.Stations
