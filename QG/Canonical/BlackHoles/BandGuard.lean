import QG.ScalarModel.BlackHoles.SharpGuard

/-! The rounded square test implies the coarse second-moment guard. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators Classical

namespace QG.Canonical.BH

private theorem guardLeg_nonneg (c : Constants) (k : Space3) : 0 ≤ Guard.leg c k := by
  unfold Guard.leg rounded
  split
  · positivity
  · unfold frequency Constants.length
    positivity

private theorem guardA_nonneg (c : Constants) {n : ℕ} (k : Shell n) : 0 ≤ Guard.A c k := by
  unfold Guard.A sumEnergy
  exact Finset.sum_nonneg fun i _ => guardLeg_nonneg c (k i)

private theorem guardB_nonneg (c : Constants) {n : ℕ} (k : Shell n) : 0 ≤ Guard.B c k := by
  unfold Guard.B sumEnergy
  refine Finset.sum_nonneg fun i _ => ?_
  have hi := guardLeg_nonneg c (k i)
  positivity

private theorem guardBandEntry_le (c : Constants) (j : ℕ) (k : Space3) :
    (if Guard.band c j k then (Guard.leg c k) ^ 2 else 0) ≤
      2 * ((Guard.leg c k) ^ 2 / (1 + Guard.leg c k)) := by
  have ha := guardLeg_nonneg c k
  split
  · rename_i hBand
    have hr : 0 < r j := by unfold r; positivity
    have hlog : Real.log (r j) ≤ r j :=
      (Real.log_le_sub_one_of_pos hr).trans (by linarith)
    have hupper : r j * Guard.leg c k < Real.log (r j) := hBand.2
    have hlt : Guard.leg c k < 1 := (mul_lt_mul_iff_right₀ hr).mp (by
      simpa only [mul_one] using hupper.trans_le hlog)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + Guard.leg c k)]
    calc
      _ ≤ (Guard.leg c k) ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = _ := mul_comm _ _
  · positivity

private theorem guardBandSum_bounds (c : Constants) {n : ℕ} (k : Shell n) (j : ℕ) :
    0 ≤ (∑ i, if Guard.band c j (k i) then (Guard.leg c (k i)) ^ 2 else 0) ∧
      (∑ i, if Guard.band c j (k i) then (Guard.leg c (k i)) ^ 2 else 0) ≤ 2 * Guard.B c k := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    split <;> positivity
  · unfold Guard.B sumEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => guardBandEntry_le c j (k i)

theorem square_bounds (c : Constants) (s : Schedule) {n : ℕ} (k : Shell n) :
    0 ≤ Guard.square c s k ∧ Guard.square c s k ≤ 2 * Guard.B c k := by
  let f := fun j : ℕ => (s.χ j (Guard.A c k)) ^ 2 *
    ∑ i, if Guard.band c j (k i) then (Guard.leg c (k i)) ^ 2 else 0
  have hnonneg (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (sq_nonneg _) (guardBandSum_bounds c k j).1
  have hle (j : ℕ) : f j ≤ (s.χ j (Guard.A c k)) ^ 2 * (2 * Guard.B c k) :=
    mul_le_mul_of_nonneg_left (guardBandSum_bounds c k j).2 (sq_nonneg _)
  have hpartition := s.inactive.2.2.2.2 (Guard.A c k) (guardA_nonneg c k)
  have hcomparison := hpartition.mul_right (2 * Guard.B c k)
  have hf := Summable.of_nonneg_of_le hnonneg hle hcomparison.summable
  change 0 ≤ ∑' j, f j ∧ (∑' j, f j) ≤ 2 * Guard.B c k
  refine ⟨tsum_nonneg hnonneg, (hasSum_le hle hf.hasSum hcomparison).trans ?_⟩
  exact mul_le_of_le_one_left (by positivity [guardB_nonneg c k])
    (sub_le_self _ (sq_nonneg _))

theorem coarse_of_sharp (c : Constants) (s : Schedule) {n : ℕ} (k : Shell n) {base J : ℝ}
    (h : Guard.sharp c s base J k) : J ≤ 2 * Guard.B c k :=
  (show J ≤ Guard.square c s k from h.2.2.2).trans (square_bounds c s k).2

end QG.Canonical.BH
