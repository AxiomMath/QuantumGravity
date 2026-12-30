import QG.Scalar.Measurements.Stations.Waves.StationWaveSeparated

/-! Summation of the two signs on a time-frequency band. -/

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardSigns {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > (0:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] {H : ℝ}, 1 ≤ H →
    ∀ (S : Finset (ModeIndex × ℤ)) (y v : ModeIndex × ℤ → E)
      (r : ModeIndex × ℤ → ℝ),
    (∀ i ∈ S, H ≤ 1+|(i.2:ℝ)|) →
    (∀ i ∈ S, 0 ≤ i.2 →
      ‖y i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) →
    (∀ i ∈ S, i.2 < 0 →
      ‖v i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) →
    (∀ T ⊆ S, (∀ i ∈ T, i.2 < 0) →
      ‖∑ i ∈ T, y i‖^2 ≤ ‖∑ i ∈ T, v i‖^2 + B/H * ∑ i ∈ T, (r i)^2) →
    ‖∑ i ∈ S, y i‖^2 ≤ C/H * ∑ i ∈ S, (r i)^2 := by
  obtain ⟨K, hK, hSeparated⟩ := stationWaveSeparated
  let A' := (2:ℝ)^13 * A
  have hA' : 0 ≤ A' := mul_nonneg (by positivity) hA
  let D := K * A'^2 + B + 1
  have hD : 0 < D :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hK.le (sq_nonneg _)) hB) zero_lt_one
  refine ⟨2 * D, mul_pos two_pos hD, ?_⟩
  intro E _ H hH S y v r hBand hy hv hCompare
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hHpow : H ≤ H^18 := le_self_pow₀ hH (by decide)
  have hK' : 0 ≤ K * A'^2 := mul_nonneg hK.le (sq_nonneg _)
  let energy (T : Finset (ModeIndex × ℤ)) := ∑ i ∈ T, (r i)^2
  have hEnergy (T : Finset (ModeIndex × ℤ)) : 0 ≤ energy T :=
    Finset.sum_nonneg fun i _ => sq_nonneg (r i)
  have hBound (T : Finset (ModeIndex × ℤ)) (hTS : T ⊆ S) (z : ModeIndex × ℤ → E)
      (hz : ∀ i ∈ T, ‖z i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) :
      ‖∑ i ∈ T, z i‖^2 ≤ K * A'^2 / H * energy T := by
    have hPoint (i : ModeIndex × ℤ) (hi : i ∈ T) :
        ‖z i‖ ≤ A' * r i / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 := by
      let q := 1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|
      let q' := 1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|
      have hq : 0 < q := by dsimp only [q]; positivity
      have hq' : 0 < q' := by dsimp only [q']; positivity
      have hScale : q' ≤ 2 * q := by
        dsimp only [q, q']
        linarith only [hBand i (hTS hi), Nat.cast_nonneg (α := ℝ) i.1.degree, abs_nonneg (i.2:ℝ)]
      have hPow : q'^13 ≤ (2:ℝ)^13 * q^13 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hq'.le hScale 13
      have hr : 0 ≤ A * r i := by
        have h := (le_div_iff₀ (pow_pos hq 13)).mp ((norm_nonneg _).trans (hz i hi))
        simpa only [zero_mul] using h
      have hr' : 0 ≤ A' * r i := by
        rw [show A' * r i = (2:ℝ)^13 * (A * r i) by exact mul_assoc _ _ _]
        exact mul_nonneg (by positivity) hr
      calc
        _ ≤ A * r i / q^13 := hz i hi
        _ = A' * r i / ((2:ℝ)^13 * q^13) := by
          dsimp only [A']
          rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ)^13 ≠ 0)]
        _ ≤ _ := div_le_div_of_nonneg_left hr' (pow_pos hq' 13) hPow
    have hWeighted : (∑ i ∈ T, (r i)^2 / (1+(i.1.degree:ℝ))) ≤ energy T :=
      Finset.sum_le_sum fun i _ =>
        div_le_self (sq_nonneg (r i)) (le_add_of_nonneg_right (Nat.cast_nonneg _))
    calc
      _ ≤ K * A'^2 / H^18 * ∑ i ∈ T, (r i)^2 / (1+(i.1.degree:ℝ)) :=
        hSeparated hH hA' T z r hPoint
      _ ≤ K * A'^2 / H^18 * energy T :=
        mul_le_mul_of_nonneg_left hWeighted (div_nonneg hK' (pow_nonneg hH₀.le _))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hK' hH₀ hHpow) (hEnergy T)
  classical
  let Sneg := S.filter (fun i => i.2 < 0)
  let Spos := S.filter (fun i => ¬ i.2 < 0)
  have hSN : Sneg ⊆ S := Finset.filter_subset _ _
  have hSP : Spos ⊆ S := Finset.filter_subset _ _
  have hNeg (i : ModeIndex × ℤ) (hi : i ∈ Sneg) : i.2 < 0 := (Finset.mem_filter.mp hi).2
  have hPos (i : ModeIndex × ℤ) (hi : i ∈ Spos) : 0 ≤ i.2 := le_of_not_gt (Finset.mem_filter.mp hi).2
  have hSplitY : (∑ i ∈ Sneg, y i) + (∑ i ∈ Spos, y i) = ∑ i ∈ S, y i :=
    Finset.sum_filter_add_sum_filter_not S (fun i => i.2 < 0) y
  have hSplitEnergy : energy Sneg + energy Spos = energy S :=
    Finset.sum_filter_add_sum_filter_not S (fun i => i.2 < 0) (fun i => (r i)^2)
  have hPosCost : ‖∑ i ∈ Spos, y i‖^2 ≤ D/H * energy Spos :=
    (hBound Spos hSP y (fun i hi => hy i (hSP hi) (hPos i hi))).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by dsimp only [D]; linarith only [hB]) hH₀.le)
        (hEnergy Spos))
  have hNegCost : ‖∑ i ∈ Sneg, y i‖^2 ≤ D/H * energy Sneg := by
    calc
      _ ≤ ‖∑ i ∈ Sneg, v i‖^2 + B/H * energy Sneg := hCompare Sneg hSN hNeg
      _ ≤ K * A'^2/H * energy Sneg + B/H * energy Sneg :=
        add_le_add (hBound Sneg hSN v (fun i hi => hv i (hSN hi) (hNeg i hi))) le_rfl
      _ = (K * A'^2+B)/H * energy Sneg := by rw [add_div, add_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH₀.le) (hEnergy Sneg)
  calc
    _ = ‖(∑ i ∈ Sneg, y i) + (∑ i ∈ Spos, y i)‖^2 := by rw [hSplitY]
    _ ≤ (‖∑ i ∈ Sneg, y i‖ + ‖∑ i ∈ Spos, y i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2 * (‖∑ i ∈ Sneg, y i‖^2 + ‖∑ i ∈ Spos, y i‖^2) := by
      nlinarith only [sq_nonneg (‖∑ i ∈ Sneg, y i‖ - ‖∑ i ∈ Spos, y i‖)]
    _ ≤ 2 * (D/H * energy Sneg + D/H * energy Spos) :=
      mul_le_mul_of_nonneg_left (add_le_add hNegCost hPosCost) zero_le_two
    _ = (2*D)/H * energy S := by
      rw [← mul_add, hSplitEnergy]
      ring

end QG.Scalar.Measurements.Stations
