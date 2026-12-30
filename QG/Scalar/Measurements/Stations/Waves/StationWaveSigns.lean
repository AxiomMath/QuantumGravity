import QG.Scalar.Measurements.Stations.Waves.StationWaveSeparated

/-! Finite-sum transfer from the two frequency signs and the signed CCR comparison. -/

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The direct and conjugated sign tests, with the negative-list comparison,
give a uniform bound on every finite list. -/
theorem stationWaveSigns {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > (0:ℝ), ∀ {E : Type*} [NormedAddCommGroup E]
      (y v : ModeIndex × ℤ → E) (r : ModeIndex × ℤ → ℝ),
      (∀ i : ModeIndex × ℤ, 0 ≤ i.2 →
        ‖y i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) →
      (∀ i : ModeIndex × ℤ, i.2 < 0 →
        ‖v i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) →
      (∀ S : Finset (ModeIndex × ℤ), (∀ i ∈ S, i.2 < 0) →
        ‖∑ i ∈ S, y i‖^2 ≤ ‖∑ i ∈ S, v i‖^2 + B * ∑ i ∈ S, (r i)^2 / (1+(i.1.degree:ℝ))) →
      ∀ S : Finset (ModeIndex × ℤ),
        ‖∑ i ∈ S, y i‖^2 ≤ C * ∑ i ∈ S, (r i)^2 / (1+(i.1.degree:ℝ)) := by
  obtain ⟨K, hK, hSeparated⟩ := stationWaveSeparated
  let D := K*A^2+B+1
  have hD : 0 < D := by
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hK.le (sq_nonneg _)) hB) zero_lt_one
  refine ⟨2*D, mul_pos two_pos hD, ?_⟩
  intro E _ y v r hy hv hCCR S
  classical
  let w (i : ModeIndex × ℤ) := (r i)^2 / (1+(i.1.degree:ℝ))
  have hw (i : ModeIndex × ℤ) : 0 ≤ w i := by dsimp only [w]; positivity
  let Sneg := S.filter (fun i => i.2 < 0)
  let Spos := S.filter (fun i => ¬ i.2 < 0)
  have hneg (i : ModeIndex × ℤ) (hi : i ∈ Sneg) : i.2 < 0 := (Finset.mem_filter.mp hi).2
  have hpos (i : ModeIndex × ℤ) (hi : i ∈ Spos) : 0 ≤ i.2 := le_of_not_gt (Finset.mem_filter.mp hi).2
  have hSplitY : (∑ i ∈ Sneg, y i) + (∑ i ∈ Spos, y i) = ∑ i ∈ S, y i :=
    Finset.sum_filter_add_sum_filter_not S (fun i => i.2 < 0) y
  have hSplitW : (∑ i ∈ Sneg, w i) + (∑ i ∈ Spos, w i) = ∑ i ∈ S, w i :=
    Finset.sum_filter_add_sum_filter_not S (fun i => i.2 < 0) w
  have hPos : ‖∑ i ∈ Spos, y i‖^2 ≤ D * ∑ i ∈ Spos, w i := by
    have hBound : ‖∑ i ∈ Spos, y i‖^2 ≤ K*A^2 * ∑ i ∈ Spos, w i := by
      simpa only [one_pow, div_one, w] using
        hSeparated (H := 1) le_rfl hA Spos y r (fun i hi => hy i (hpos i hi))
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [D]; linarith only [hB]) (Finset.sum_nonneg fun i _ => hw i))
  have hNeg : ‖∑ i ∈ Sneg, y i‖^2 ≤ D * ∑ i ∈ Sneg, w i := by
    have hBound : ‖∑ i ∈ Sneg, v i‖^2 ≤ K*A^2 * ∑ i ∈ Sneg, w i := by
      simpa only [one_pow, div_one, w] using
        hSeparated (H := 1) le_rfl hA Sneg v r (fun i hi => hv i (hneg i hi))
    calc
      _ ≤ ‖∑ i ∈ Sneg, v i‖^2 + B * ∑ i ∈ Sneg, w i := hCCR Sneg hneg
      _ ≤ K*A^2 * (∑ i ∈ Sneg, w i) + B * ∑ i ∈ Sneg, w i := add_le_add hBound le_rfl
      _ = (K*A^2+B) * ∑ i ∈ Sneg, w i := by rw [add_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Finset.sum_nonneg fun i _ => hw i)
  calc
    _ = ‖(∑ i ∈ Sneg, y i) + (∑ i ∈ Spos, y i)‖^2 := by rw [hSplitY]
    _ ≤ (‖∑ i ∈ Sneg, y i‖ + ‖∑ i ∈ Spos, y i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2 * (‖∑ i ∈ Sneg, y i‖^2 + ‖∑ i ∈ Spos, y i‖^2) := by
      nlinarith only [sq_nonneg (‖∑ i ∈ Sneg, y i‖ - ‖∑ i ∈ Spos, y i‖)]
    _ ≤ 2 * (D * (∑ i ∈ Sneg, w i) + D * ∑ i ∈ Spos, w i) :=
      mul_le_mul_of_nonneg_left (add_le_add hNeg hPos) zero_le_two
    _ = _ := by rw [← mul_add, hSplitW, ← mul_assoc]

end QG.Scalar.Measurements.Stations
