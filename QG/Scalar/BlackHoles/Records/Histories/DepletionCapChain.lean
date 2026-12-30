import QG.Scalar.BlackHoles.Records.Histories.TerminalProbability
import QG.Scalar.BlackHoles.Records.Histories.ThermalDepletionEntry

/-! Accumulation of first-passage bounds through the prescribed mass layers. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- A failed cap at the end of a finite layer schedule must be charged
either to the initial cap failure or to one of the individual passages.
The condition of remaining outside dimension one propagates backwards. -/
theorem depletionCapChain_failure_le (hR : 0 < R) (round cap : ℕ → ℕ) (n : ℕ)
    (hround : Monotone round) (bound : ℕ → ℝ)
    (hstep : ∀ k < n, pathEventWeight t (fun π =>
        prior t π (t.slots * round k) ≤ cap k ∧ cap (k + 1) < prior t π (t.slots * round (k + 1)) ∧
          1 < D d R (prior t π (t.slots * round (k + 1)))) ≤ bound k) :
    pathEventWeight t (fun π => cap n < prior t π (t.slots * round n) ∧
      1 < D d R (prior t π (t.slots * round n))) ≤
      pathEventWeight t (fun π => cap 0 < prior t π (t.slots * round 0)) +
        ∑ k ∈ Finset.range n, bound k := by
  let E (k : ℕ) (π : Path t) :=
    cap k < prior t π (t.slots * round k) ∧ 1 < D d R (prior t π (t.slots * round k))
  let C (k : ℕ) (π : Path t) := prior t π (t.slots * round k) ≤ cap k ∧ E (k+1) π
  have hrec (k : ℕ) : pathEventWeight t (E (k+1)) ≤
      pathEventWeight t (E k) + pathEventWeight t (C k) := by
    unfold pathEventWeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun π _ => ?_
    have hp := path_probability_nonneg t hR π
    by_cases h : E (k+1) π
    · have hlevel := prior_antitone t π (Nat.mul_le_mul_left t.slots (hround (Nat.le_succ k)))
      have hD := h.2.trans_le (dimension_mono d hR hlevel)
      by_cases ha : cap k < prior t π (t.slots * round k)
      · have he : E k π := ⟨ha, hD⟩
        have hc : ¬ C k π := fun hc => ha.not_ge hc.1
        simp [h, he, hc]
      · have hc : C k π := ⟨le_of_not_gt ha,h⟩
        have he : ¬ E k π := fun he => ha he.1
        simp [h, he, hc]
    · simp only [h, ite_false]
      exact add_nonneg (by split_ifs <;> first | exact hp | exact le_rfl)
        (by split_ifs <;> first | exact hp | exact le_rfl)
  change pathEventWeight t (E n) ≤ _
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    exact pathEventWeight_mono t hR (fun _ _ h => h.1)
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (hrec n).trans (add_le_add (ih (fun k hk => hstep k (hk.trans (Nat.lt_succ_self n))))
      (hstep n (Nat.lt_succ_self n)))

end QG.Scalar.Records
