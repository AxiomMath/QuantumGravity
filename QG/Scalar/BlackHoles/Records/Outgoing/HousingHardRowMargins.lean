import QG.Scalar.BlackHoles.Records.Outgoing.HousingBodyBands

/-! Exact unshifted hard-row tests after adjoining soft residual momenta. -/

noncomputable section

open scoped Classical BigOperators

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH QG.Canonical.BH.Driven

variable {c : Constants} {b : Radius} {p : Body.Calibration b}

private theorem housing_bandSum_append {n m : ℕ} (k : Shell n) (l : Shell m) (U : Set ℝ) :
    Body.bandSum c (Fin.addCases k l) U = Body.bandSum c k U + Body.bandSum c l U := by
  unfold Body.bandSum
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

private theorem housing_num_append {n m : ℕ} (k : Shell n) (l : Shell m) (U : Set ℝ) :
    Body.num c (Fin.addCases k l) U = Body.num c k U + Body.num c l U := by
  simp only [Body.num, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

/-- Conditions on appended modes that preserve the filling, second-marker and hard reads. -/
structure HousingSoftResidual {m : ℕ} (c : Constants) (a : ℝ) (l : Shell m) : Prop where
  low : ∀ i, frequency c (l i) ∈ Body.low a
  notFilling : ∀ i, frequency c (l i) ∉ Body.filling a
  notHard : ∀ i, frequency c (l i) ∉ Body.hardBand a
  notSecondMarker : ∀ i, ¬ Body.secondMarker a (frequency c (l i))

/-- Appending ordinary legs preserves the hard row under the exact total
momentum of the added legs. -/
theorem housing_hardRow_test_append_of_totalMomentum {a : ℝ} {n m : ℕ} (q : Space3)
    (k : Shell n) (l : Shell m) (σ : Spins n) (τ : Spins m)
    (hk : Body.row p c a false true q k σ) (hl : HousingSoftResidual c a l)
    (hcount : ((n + m : ℕ) : ℝ) + 3 ≤ a ^ 5)
    (hmomentum : ‖q + c.length • (∑ i : Fin n, k i)‖ + ‖c.length • (∑ i : Fin m, l i)‖ ≤ a ^ (1 / 16 : ℝ))
    (hlow : Body.bandSum c k (Body.low a) + ∑ i, frequency c (l i) ≤ a / 3) :
    Body.row p c a false true q (Fin.addCases k l) (Fin.addCases σ τ) := by
  have hfill : Body.bandSum c l (Body.filling a) = 0 := by
    simp only [Body.bandSum, ite_eq_right (hl.notFilling _), Finset.sum_const_zero]
  have hhard : Body.bandSum c l (Body.hardBand a) = 0 := by
    simp only [Body.bandSum, ite_eq_right (hl.notHard _), Finset.sum_const_zero]
  have hhn : Body.num c l (Body.hardBand a) = 0 := by
    simp only [Body.num, Finset.card_eq_sum_ones, Finset.sum_filter,
      ite_eq_right (hl.notHard _), Finset.sum_const_zero]
  have hsec : Body.num c l {v | Body.secondMarker a v} = 0 := by
    simp only [Body.num, Finset.card_eq_sum_ones, Finset.sum_filter,
      Set.mem_ofPred_eq, ite_eq_right (hl.notSecondMarker _), Finset.sum_const_zero]
  have hlow' : Body.bandSum c l (Body.low a) = ∑ i, frequency c (l i) := by
    simp only [Body.bandSum, ite_eq_left (hl.low _)]
  have hf {t : ℕ} (w : Shell t) : Body.price p c a true w - Body.bandSum c w (Body.low a) =
      Body.charge p true (a * Body.bandSum c w (Body.filling a)) := by
    simp only [Body.price, ↓reduceIte, add_sub_cancel_right]
  have hs : (∑ i : Fin (n + m), Fin.addCases k l i) = (∑ i, k i) + ∑ i, l i := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  have hmom : ‖q + c.length • (∑ i : Fin (n + m), Fin.addCases k l i)‖ ≤ a ^ (1 / 16 : ℝ) := by
    rw [hs, smul_add, ← add_assoc]
    exact (norm_add_le _ _).trans hmomentum
  unfold Body.row at hk ⊢
  dsimp only at hk ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, false_and, or_false, hf] at hk ⊢
  rw [housing_bandSum_append, hfill, add_zero, housing_num_append, hsec, add_zero]
  rw [housing_num_append, hhn, add_zero, housing_bandSum_append, hlow', housing_bandSum_append,
    hhard, add_zero]
  obtain ⟨hq, _, _, hprice, hreads, hsecond, hhcount, _, hclose⟩ := hk
  refine ⟨hq, hcount, hmom, hprice, ?_, hsecond, hhcount, hlow, hclose⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [Fin.addCases_left] using hreads j
  · intro j
    exact Or.inl (by simpa only [Fin.addCases_right] using hl.low j)

/-- The canonical hard-row predicate is preserved when the additional residual
momenta are all low and the count, total momentum and low-energy margins accommodate them. -/
theorem housing_hardRow_test_append {a : ℝ} {n m : ℕ} (q : Space3)
    (k : Shell n) (l : Shell m) (σ : Spins n) (τ : Spins m)
    (hk : Body.row p c a false true q k σ) (hl : HousingSoftResidual c a l)
    (hcount : ((n + m : ℕ) : ℝ) + 3 ≤ a ^ 5)
    (hmomentum : ‖q + c.length • (∑ i : Fin n, k i)‖ + ∑ i, frequency c (l i) ≤ a ^ (1 / 16 : ℝ))
    (hlow : Body.bandSum c k (Body.low a) + ∑ i, frequency c (l i) ≤ a / 3) :
    Body.row p c a false true q (Fin.addCases k l) (Fin.addCases σ τ) := by
  apply housing_hardRow_test_append_of_totalMomentum q k l σ τ hk hl hcount _ hlow
  have hlMag : ‖c.length • (∑ i, l i)‖ ≤ ∑ i, frequency c (l i) := by
    have hlen : 0 ≤ c.length := Real.sqrt_nonneg _
    rw [Finset.smul_sum]
    simpa only [norm_smul, Real.norm_of_nonneg hlen, frequency] using
      norm_sum_le (s := Finset.univ) (fun i : Fin m => c.length • l i)
  exact (add_le_add_right hlMag _).trans hmomentum

end QG.Scalar.Records
