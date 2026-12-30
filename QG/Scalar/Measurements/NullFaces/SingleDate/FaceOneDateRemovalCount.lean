import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateWeightedRemovalWords
import Mathlib.Combinatorics.Enumerative.Stirling

/-! Count-weighted removal budgets as nonnegative sums of ordered-word masses. -/

noncomputable section

open QG.ScalarModel QG.Oscillator

namespace QG.Scalar.Laboratory

private theorem level_remove {n : ℕ} {v : Occupation n} {i : Fin n}
    (hi : 0 < v i) : level (v - step i) = level v - 1 := by
  have h := congrArg level (tsub_add_cancel_of_le (step_le hi))
  rw [level_add_step] at h
  omega

/-- Summing all ordered removals gives the falling factorial of the
total occupation, with its exact zero on undersupplied occupations. -/
theorem oneDateRemovalWordsSymbol_falling {n : ℕ} (r : ℕ) (v : Occupation n) :
    oneDateRemovalWordsSymbol (List.replicate r (fun _ : Fin n => 1)) (fun _ => 1) v =
      ((level v).descFactorial r : ℝ) := by
  induction r generalizing v with
  | zero => simp [oneDateRemovalWordsSymbol]
  | succ r ih =>
    simp only [List.replicate_succ, oneDateRemovalWordsSymbol, one_pow, one_mul, ih]
    have hFactor : (level v).descFactorial (r + 1) =
        level v * (level v - 1).descFactorial r := by
      cases hv : level v with
      | zero => simp
      | succ d => simpa using Nat.succ_descFactorial_succ d r
    rw [hFactor, Nat.cast_mul, show (level v : ℝ) = ∑ i : Fin n, (v i : ℝ) by
      simp only [level, Nat.cast_sum], Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : v i = 0
    · simp [hi]
    · rw [level_remove (Nat.pos_of_ne_zero hi)]

/-- One weighted removal followed by an ordinary word sees the same
falling factorial evaluated on the remaining occupation. -/
theorem oneDateRemovalWordsSymbol_marked_falling {n : ℕ}
    (r : ℕ) (w : Fin n → ℝ) (v : Occupation n) :
    oneDateRemovalWordsSymbol (w :: List.replicate r (fun _ : Fin n => 1)) (fun _ => 1) v =
      (∑ i, (w i)^2 * (v i : ℝ)) * ((level v - 1).descFactorial r : ℝ) := by
  simp only [oneDateRemovalWordsSymbol, oneDateRemovalWordsSymbol_falling, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v i = 0
  · simp [hi]
  · rw [level_remove (Nat.pos_of_ne_zero hi)]

/-- The nonnegative coefficient from first expanding the shifted power
and then expanding each ordinary power in descending factorials. -/
def oneDateRemovalCountCoeff (s d j r : ℕ) : ℝ :=
  ((d.choose j * s ^ (d - j) * j.stirlingSecond r : ℕ) : ℝ)

theorem oneDateRemovalCountCoeff_nonneg (s d j r : ℕ) :
    0 ≤ oneDateRemovalCountCoeff s d j r :=
  Nat.cast_nonneg _

private theorem shiftedCountPower (s d q : ℕ) :
    ((s : ℝ) + q)^d =
      ∑ j ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (j + 1),
        oneDateRemovalCountCoeff s d j r * (q.descFactorial r : ℝ) := by
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  have hPow : (q : ℝ)^j = ∑ r ∈ Finset.range (j + 1),
      (j.stirlingSecond r : ℝ) * (q.descFactorial r : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial q j
  rw [hPow, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [oneDateRemovalCountCoeff, Nat.cast_mul, Nat.cast_pow]
  ring

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

local notation "G" => core hh U
local notation "W" => weight hh U

private theorem sum_countWords (s d : ℕ) (a : Occupation n → ℝ) (q : Occupation n → ℕ)
    (p : CorePoly n) (words : ℕ → List (Fin n → ℝ))
    (hSymbol : ∀ r v, oneDateRemovalWordsSymbol (words r) (fun _ => 1) v =
      a v * ((q v).descFactorial r : ℝ)) :
    ∑ j ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (j + 1),
      oneDateRemovalCountCoeff s d j r * oneDateRemovalWordsSq hh U (words r) (fun _ => 1) p =
        ∑ v ∈ ((polyBasis hh U).repr p).support,
          (a v * ((s : ℝ) + q v)^d) * ‖(polyBasis hh U).repr p v‖^2 := by
  simp only [oneDateRemovalWordsSq_eq, weight_form, hSymbol]
  simp_rw [Finset.mul_sum, Finset.sum_comm (t := ((polyBasis hh U).repr p).support)]
  apply Finset.sum_congr rfl
  intro v _
  rw [shiftedCountPower]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- The count term decomposes exactly into square sums of unweighted
words of length at most twice the graph order. -/
theorem oneDateRemovalCount_unweighted_sq (m : ℕ) (p : CorePoly n) :
    ‖G (W (fun v => (1 + (level v : ℝ))^m) p)‖^2 =
      ∑ j ∈ Finset.range (2 * m + 1), ∑ r ∈ Finset.range (j + 1),
        oneDateRemovalCountCoeff 1 (2 * m) j r *
          oneDateRemovalWordsSq hh U (List.replicate r (fun _ : Fin n => 1)) (fun _ => 1) p := by
  rw [sum_countWords hh U 1 (2 * m) (fun _ => 1) level p _ (by
    intro r v
    simp [oneDateRemovalWordsSymbol_falling])]
  rw [weight_norm_sq]
  simp only [one_mul, Nat.cast_one, ← pow_mul, Nat.mul_comm m 2]

/-- The row term decomposes into words of length at most twice the graph
order plus one, with one weighted first removal. -/
theorem oneDateRemovalCount_marked_sq (m : ℕ) (w : Fin n → ℝ) (p : CorePoly n) :
    ∑ i, (w i)^2 *
        ‖G (W (fun v => (2 + (level v : ℝ))^m) (annihilate hbar i p))‖^2 =
      ∑ j ∈ Finset.range (2 * m + 1), ∑ r ∈ Finset.range (j + 1),
        oneDateRemovalCountCoeff 2 (2 * m) j r *
          oneDateRemovalWordsSq hh U (w :: List.replicate r (fun _ : Fin n => 1))
            (fun _ => 1) p := by
  change oneDateRemovalWordsSq hh U [w] (fun v => (2 + (level v : ℝ))^m) p = _
  rw [sum_countWords hh U 2 (2 * m) (fun v => ∑ i, (w i)^2 * (v i : ℝ))
    (fun v => level v - 1) p _ (oneDateRemovalWordsSymbol_marked_falling · w)]
  rw [oneDateRemovalWordsSq_eq, weight_form]
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  simp only [oneDateRemovalWordsSymbol, ← pow_mul, Nat.mul_comm m 2, Nat.cast_ofNat, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : v i = 0
  · simp [hi]
  · rw [level_remove (Nat.pos_of_ne_zero hi)]

end QG.Scalar.Laboratory
