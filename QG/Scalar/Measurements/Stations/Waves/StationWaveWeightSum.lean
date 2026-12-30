import QG.Scalar.Measurements.Stations.Waves.StationWaveEnergySum
import QG.Scalar.Measurements.Stations.Waves.StationWaveWeighted

/-! Summability for a propagated energy bounded by the cumulative trace energy. -/

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveWeight_sum (A : ℕ → ℕ → ℝ) (hA : ∀ j q, 0 ≤ A j q)
    {L : ℝ} (hL : 0 ≤ L) (j q : ℕ) :
    ∃ C > (0:ℝ), ∀ {N Q : ℝ}, 1 ≤ N → 0 ≤ Q →
    ∀ (B : ℕ → ModeIndex → ℝ) (E : ModeIndex → ℝ),
      (∀ i ≤ j, ∀ m, 0 ≤ B i m) → (∀ m, 0 ≤ E m) →
      (∀ m, E m ≤ L * stationWaveWeight (1+(m.degree:ℝ)) j (fun i => B i m)) →
      (∀ i ≤ j, ∀ r : ℕ,
        let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*r) * B i m
        Summable f ∧ (∑' m, f m) ≤ A i r * N^(2*(i+r)+1) * Q) →
      let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) * E m
      Summable f ∧ (∑' m, f m) ≤ C * N^(2*(j+q)+1) * Q := by
  obtain ⟨C₀,hC₀,hCore⟩ := stationWaveEnergySum (fun _ => 1) A (fun _ => zero_le_one) hA j q
  refine ⟨1+L*C₀,by positivity,?_⟩
  intro N Q hN hQ B E hB hE hPoint hTrace f
  let D (m : ModeIndex) := 1+(m.degree:ℝ)
  let W (i : ℕ) (m : ModeIndex) := stationWaveWeight (D m) i (fun a => B a m)
  have hW (i : ℕ) (hi : i ≤ j) (m : ModeIndex) : 0 ≤ W i m := by
    unfold W stationWaveWeight
    refine Finset.sum_nonneg fun a ha => ?_
    exact mul_nonneg (pow_nonneg (by dsimp only [D]; positivity) _)
      (hB a ((Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans hi) m)
  have hRec (i : ℕ) (hi : i ≤ j) (m : ModeIndex) :
      W i m ≤ B i m + (D m)^2 * ∑ a ∈ Finset.range i, W a m := by
    cases i with
    | zero => simp [W,stationWaveWeight]
    | succ i =>
      have hPrev : W i m ≤ ∑ a ∈ Finset.range (i+1), W a m :=
        Finset.single_le_sum (fun a ha => hW a ((Finset.mem_range.mp ha).le.trans hi) m)
          (Finset.mem_range.mpr (Nat.lt_succ_self i))
      have hStep : W (i+1) m = B (i+1) m + (D m)^2 * W i m :=
        stationWaveWeight_step (D m) i (fun a => B a m)
      rw [hStep]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hPrev (sq_nonneg (D m)))
  obtain ⟨hSum,hBound⟩ := hCore hN hQ B W hB hW
    (fun i hi m => by simpa only [one_mul] using hRec i hi m) hTrace
  let g (m : ModeIndex) := L * ((D m)^(2*q) * W j m)
  have hG : HasSum g (L * ∑' m, (D m)^(2*q) * W j m) := hSum.hasSum.mul_left L
  have hLe (m : ModeIndex) : f m ≤ g m := by
    calc
      f m ≤ (D m)^(2*q) * (L * W j m) :=
        mul_le_mul_of_nonneg_left (hPoint m) (by positivity)
      _ = g m := mul_left_comm _ _ _
  have hF : Summable f :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (hE m)) hLe hG.summable
  refine ⟨hF,(hF.tsum_le_tsum hLe hG.summable).trans ?_⟩
  rw [hG.tsum_eq]
  calc
    _ ≤ L * (C₀ * N^(2*(j+q)+1) * Q) := mul_le_mul_of_nonneg_left hBound hL
    _ = (L*C₀) * N^(2*(j+q)+1) * Q := by simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) hQ

end QG.Scalar.Measurements.Stations
