import QG.ScalarModel.NullProfiles

/-! Summing the propagated wave energies over angular modes. -/

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveEnergySum (L : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    (hL : ∀ j, 0 ≤ L j) (hA : ∀ j q, 0 ≤ A j q) (j q : ℕ) :
    ∃ C > (0:ℝ), ∀ {N Q : ℝ}, 1 ≤ N → 0 ≤ Q →
    ∀ (B E : ℕ → ModeIndex → ℝ),
      (∀ i ≤ j, ∀ m, 0 ≤ B i m) → (∀ i ≤ j, ∀ m, 0 ≤ E i m) →
      (∀ i ≤ j, ∀ m, E i m ≤ L i *
         (B i m + (1+(m.degree:ℝ))^2 * ∑ a ∈ Finset.range i, E a m)) →
      (∀ i ≤ j, ∀ r : ℕ,
        let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*r) * B i m
        Summable f ∧ (∑' m, f m) ≤ A i r * N^(2*(i+r)+1) * Q) →
      let f := fun m : ModeIndex => (1+(m.degree:ℝ))^(2*q) * E j m
      Summable f ∧ (∑' m, f m) ≤ C * N^(2*(j+q)+1) * Q := by
  induction j using Nat.strong_induction_on generalizing q with
  | h j ih =>
    choose C hC hLower using fun i : Fin j => ih i.val i.isLt (q+1)
    let D := L j * (A j q + ∑ i : Fin j, C i)
    have hD : 0 ≤ D := mul_nonneg (hL j)
      (add_nonneg (hA j q) (Finset.sum_nonneg fun i _ => (hC i).le))
    refine ⟨1+D, by positivity, ?_⟩
    intro N Q hN hQ B E hB hE hRec hTrace f
    let S := N^(2*(j+q)+1) * Q
    let w (r : ℕ) (m : ModeIndex) := (1+(m.degree:ℝ))^(2*r)
    let g₀ (m : ModeIndex) := w q m * B j m
    let e (i : Fin j) (m : ModeIndex) := w (q+1) m * E i m
    let g (m : ModeIndex) := L j * (g₀ m + ∑ i : Fin j, e i m)
    have hS : 0 ≤ S := mul_nonneg (pow_nonneg (zero_le_one.trans hN) _) hQ
    have hMain : Summable g₀ ∧ (∑' m, g₀ m) ≤ A j q * S := by
      simpa only [S, mul_assoc] using hTrace j le_rfl q
    have hPrev (i : Fin j) : Summable (e i) ∧ (∑' m, e i m) ≤ C i * S := by
      have hi : i.val < j := i.isLt
      obtain ⟨hSummable, hBound⟩ := hLower i hN hQ B E
        (fun k hk => hB k (hk.trans hi.le)) (fun k hk => hE k (hk.trans hi.le))
        (fun k hk => hRec k (hk.trans hi.le)) (fun k hk => hTrace k (hk.trans hi.le))
      refine ⟨hSummable, hBound.trans ?_⟩
      dsimp only [S]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hN (by omega)) (hC i).le) hQ
    have hPrevSum : HasSum (fun m => ∑ i : Fin j, e i m) (∑ i : Fin j, ∑' m, e i m) :=
      hasSum_sum (s := Finset.univ) fun i _ => (hPrev i).1.hasSum
    have hG : HasSum g (L j * ((∑' m, g₀ m) + ∑ i : Fin j, ∑' m, e i m)) :=
      (hMain.1.hasSum.add hPrevSum).mul_left _
    have hPoint (m : ModeIndex) : f m ≤ g m := by
      have hWeight : w q m * (1+(m.degree:ℝ))^2 = w (q+1) m := by
        dsimp only [w]
        rw [← pow_add, Nat.mul_add, Nat.mul_one]
      have hWeightedSum :
          w q m * ((1+(m.degree:ℝ))^2 * ∑ a ∈ Finset.range j, E a m) =
            ∑ i : Fin j, e i m := by
        rw [← mul_assoc, hWeight, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      calc
        f m ≤ w q m * (L j * (B j m + (1+(m.degree:ℝ))^2 * ∑ a ∈ Finset.range j, E a m)) :=
          mul_le_mul_of_nonneg_left (hRec j le_rfl m) (by positivity)
        _ = g m := by
          rw [mul_left_comm (w q m) (L j), mul_add, hWeightedSum]
    have hF : Summable f :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (hE j le_rfl m)) hPoint hG.summable
    refine ⟨hF, (hF.tsum_le_tsum hPoint hG.summable).trans ?_⟩
    rw [hG.tsum_eq]
    have hPreviousBound : (∑ i : Fin j, ∑' m, e i m) ≤ (∑ i : Fin j, C i) * S := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => (hPrev i).2
    calc
      _ ≤ L j * (A j q * S + (∑ i : Fin j, C i) * S) :=
        mul_le_mul_of_nonneg_left (add_le_add hMain.2 hPreviousBound) (hL j)
      _ = D * S := by dsimp only [D]; ring
      _ ≤ (1+D) * S := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hS
      _ = _ := by dsimp only [S]; rw [mul_assoc]

end QG.Scalar.Measurements.Stations
