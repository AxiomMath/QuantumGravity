import QG.Scalar.Scattering.PhaseSpace.Fractions
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.CardEmbedding

/-! Energy weights for the ordered 2↔3 spectator lift. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- Summation over two ordered distinct removal slots. -/
theorem sum_ordered_pairs {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ a : Fin 2 ↪ Fin n, f (a 0) (a 1)) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j, f i j := by
  classical
  let E := Equiv.embeddingFinSucc 1 (Fin n)
  let E₁ : (Fin 1 ↪ Fin n) ≃ Fin n := Equiv.uniqueEmbeddingEquivResult
  have hrow (a : Fin 1 ↪ Fin n) :
      (∑ b : {b // b ∉ Set.range a}, f b.1 (a 0)) =
        ∑ b ∈ Finset.univ.erase (a 0), f b (a 0) := by
    symm
    apply Finset.sum_subtype
    intro b
    have h : b ∈ Set.range a ↔ b = a 0 := by
      constructor
      · rintro ⟨i, rfl⟩
        congr 1
        exact Subsingleton.elim _ _
      · rintro rfl
        exact ⟨0, rfl⟩
    simp [h]
  calc
    _ = ∑ x : Σ a : Fin 1 ↪ Fin n, {b // b ∉ Set.range a}, f x.2.1 (x.1 0) :=
      Fintype.sum_equiv E _ _ (fun _ => rfl)
    _ = ∑ a : Fin 1 ↪ Fin n, ∑ b : {b // b ∉ Set.range a}, f b.1 (a 0) :=
      Fintype.sum_sigma _
    _ = _ := by
      simp_rw [hrow]
      exact Fintype.sum_equiv E₁ _ _ (fun _ => rfl)

/-- An unweighted third slot contributes exactly `n - 2` choices. -/
theorem sum_ordered_triples_first_two {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ a : Fin 3 ↪ Fin n, f (a 0) (a 1)) =
      ((n - 2 : ℕ) : ℝ) * ∑ a : Fin 2 ↪ Fin n, f (a 0) (a 1) := by
  classical
  let swap : (Fin 3 ↪ Fin n) ≃ (Fin 3 ↪ Fin n) :=
    (Equiv.swap (0 : Fin 3) 2).embeddingCongr (Equiv.refl _)
  let E := Equiv.embeddingFinSucc 2 (Fin n)
  have hcard (a : Fin 2 ↪ Fin n) :
      Fintype.card {b // b ∉ Set.range a} = n - 2 := by
    change Fintype.card ↥(Set.range a)ᶜ = n - 2
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
  calc
    _ = ∑ a : Fin 3 ↪ Fin n, f (a 2) (a 1) :=
      Fintype.sum_equiv swap _ _ (fun _ => rfl)
    _ = ∑ x : Σ a : Fin 2 ↪ Fin n, {b // b ∉ Set.range a}, f (x.1 1) (x.1 0) :=
      Fintype.sum_equiv E _ _ (fun _ => rfl)
    _ = ∑ a : Fin 2 ↪ Fin n, ∑ _b : {b // b ∉ Set.range a}, f (a 1) (a 0) :=
      Fintype.sum_sigma _
    _ = ((n - 2 : ℕ) : ℝ) * ∑ a : Fin 2 ↪ Fin n, f (a 1) (a 0) := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.mul_sum]
    _ = _ := by
      congr 1
      exact Fintype.sum_equiv
        ((Equiv.swap (0 : Fin 2) 1).embeddingCongr (Equiv.refl (Fin n))) _ _ (fun _ => rfl)

/-- Exact squared weight of the ordered two-leg removal array. -/
theorem ordered_pair_energy_sum {n : ℕ} (e : Fin n → ℝ) :
    (∑ a : Fin 2 ↪ Fin n, e (a 0) * e (a 1)) =
      (∑ i, e i) ^ 2 - ∑ i, e i ^ 2 := by
  rw [sum_ordered_pairs (fun i j => e i * e j)]
  apply eq_sub_of_add_eq
  rw [← Finset.sum_add_distrib]
  calc
    (∑ j, ((∑ i ∈ Finset.univ.erase j, e i * e j) + e j ^ 2)) =
        ∑ j, ∑ i, e i * e j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_two, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    _ = _ := by rw [pow_two, Finset.mul_sum]; simp_rw [Finset.sum_mul]

/-- Exact squared weight of the ordered three-leg removal array, with the
third (marked) leg carrying no energy weight. -/
theorem ordered_triple_energy_sum {n : ℕ} (e : Fin n → ℝ) :
    (∑ a : Fin 3 ↪ Fin n, e (a 0) * e (a 1)) =
      ((n - 2 : ℕ) : ℝ) * ((∑ i, e i) ^ 2 - ∑ i, e i ^ 2) := by
  rw [sum_ordered_triples_first_two (fun i j => e i * e j), ordered_pair_energy_sum e]

/-- Energy-band bounds for the pair and triple arrays on the massless
canonical shells. Each statement includes the empty-array cases. -/
theorem removal_energy_array_sq_bounds {n : ℕ} (p : Shell n) {D : ℝ}
    (hD : (total p).1 ≤ D) :
    (∑ a : Fin 2 ↪ Fin n, (Real.sqrt (‖p (a 0)‖ * ‖p (a 1)‖)) ^ 2) ≤ D ^ 2 ∧
    (∑ a : Fin 3 ↪ Fin n, (Real.sqrt (‖p (a 0)‖ * ‖p (a 1)‖)) ^ 2) ≤
      ((n - 2 : ℕ) : ℝ) * D ^ 2 := by
  have hE : ∑ i, ‖p i‖ ≤ D := by simpa only [total, Prod.fst_sum, nullVec] using hD
  have hsq := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => norm_nonneg (p i))) hE 2
  have hn : 0 ≤ ∑ i, ‖p i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : (∑ i, ‖p i‖) ^ 2 - ∑ i, ‖p i‖ ^ 2 ≤ D ^ 2 := by linarith only [hsq, hn]
  simp_rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [ordered_pair_energy_sum (fun i => ‖p i‖), ordered_triple_energy_sum (fun i => ‖p i‖)]
  exact ⟨hb, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)⟩

/-- The energy-band ℓ² costs of the two ordered arrays. -/
theorem removal_energy_array_norm_bounds {n : ℕ} (p : Shell n) {D : ℝ}
    (hD : (total p).1 ≤ D) :
    Real.sqrt (∑ a : Fin 2 ↪ Fin n, ‖p (a 0)‖ * ‖p (a 1)‖) ≤ D ∧
    Real.sqrt (∑ a : Fin 3 ↪ Fin n, ‖p (a 0)‖ * ‖p (a 1)‖) ≤
      D * Real.sqrt ((n - 2 : ℕ) : ℝ) := by
  have hE₀ : 0 ≤ (total p).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD₀ : 0 ≤ D := hE₀.trans hD
  obtain ⟨h₂, h₃⟩ := removal_energy_array_sq_bounds p hD
  simp_rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h₂ h₃
  constructor
  · exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq hD₀)
  · exact (Real.sqrt_le_sqrt h₃).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hD₀, mul_comm])

/-- The invariant mass square of a canonical massless pair. -/
theorem null_pair_mass_sq (p q : Space3) :
    invariantMass (nullVec p + nullVec q) ^ 2 = -2 * minkowski (nullVec p) (nullVec q) := by
  have h : minkowski (nullVec p + nullVec q) (nullVec p + nullVec q) =
      2 * minkowski (nullVec p) (nullVec q) := by
    simp only [minkowski, nullVec, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm q p]
    ring
  rw [invariantMass, h, Real.sq_sqrt (by linarith [minkowski_null_nonpos p q])]
  ring

/-- Each pair invariant is controlled by the product of the lab-frame
energies, with no lower bound on either energy. -/
theorem null_pair_mass_sq_le_energy (p q : Space3) :
    invariantMass (nullVec p + nullVec q) ^ 2 ≤ 4 * (‖p‖ * ‖q‖) := by
  rw [null_pair_mass_sq, minkowski, nullVec, nullVec]
  linarith only [(abs_le.mp (abs_real_inner_le_norm p q)).1]

private theorem total_mass_sq {n : ℕ} (p : Shell n) :
    invariantMass (total p) ^ 2 = -minkowski (total p) (total p) := by
  rw [invariantMass, Real.sq_sqrt]
  apply neg_nonneg.mpr
  rw [total, minkowski_sum_left]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [minkowski_sum_right]
  exact Finset.sum_nonpos fun j _ => minkowski_null_nonpos (p i) (p j)

/-- The two selected slots are moved to positions 0 and 1, with the
omitted slot moved to position 2. -/
def heavySlotPermutation (a : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 2 a

@[simp] theorem heavySlotPermutation_last (a : Fin 3) : heavySlotPermutation a 2 = a :=
  Equiv.swap_apply_left 2 a

/-- The pair invariant obtained by omitting the indicated third-shell slot. -/
def omittedPairMassSq (q : Shell 3) (a : Fin 3) : ℝ :=
  invariantMass (nullVec (q (heavySlotPermutation a 0)) +
    nullVec (q (heavySlotPermutation a 1))) ^ 2

/-- The three two-leg virtualities exhaust the three-leg mass square. -/
theorem omitted_pair_mass_sq_sum (q : Shell 3) :
    (∑ a, omittedPairMassSq q a) = invariantMass (total q) ^ 2 := by
  rw [total_mass_sq]
  conv_rhs =>
    rw [total, minkowski_sum_left]
    simp only [minkowski_sum_right]
  simp only [Fin.sum_univ_three,
    omittedPairMassSq, heavySlotPermutation, null_pair_mass_sq, Equiv.swap_apply_def]
  norm_num
  have h0 (a : Fin 3) : minkowski (nullVec (q a)) (nullVec (q a)) = 0 := by
    simp [minkowski, nullVec, pow_two]
  rw [h0 0, h0 1, h0 2, minkowski_comm (nullVec (q 2)) (nullVec (q 1)),
    minkowski_comm (nullVec (q 2)) (nullVec (q 0)),
    minkowski_comm (nullVec (q 1)) (nullVec (q 0))]
  ring

/-- Choose a maximum pair invariant, breaking ties by the least omitted slot. -/
def heavyPairOmit (q : Shell 3) : Fin 3 :=
  if omittedPairMassSq q 1 ≤ omittedPairMassSq q 0 ∧
      omittedPairMassSq q 2 ≤ omittedPairMassSq q 0 then 0
  else if omittedPairMassSq q 2 ≤ omittedPairMassSq q 1 then 1 else 2

theorem heavyPairOmit_max (q : Shell 3) (i : Fin 3) :
    omittedPairMassSq q i ≤ omittedPairMassSq q (heavyPairOmit q) := by
  unfold heavyPairOmit
  split_ifs with h₀ h₁
  · fin_cases i
    · exact le_rfl
    · exact h₀.1
    · exact h₀.2
  · fin_cases i
    · by_contra! h
      exact h₀ ⟨h.le, h₁.trans h.le⟩
    · exact le_rfl
    · exact h₁
  · fin_cases i
    · by_contra! h
      exact h₀ ⟨(le_of_not_ge h₁).trans h.le, h.le⟩
    · exact le_of_not_ge h₁
    · exact le_rfl

theorem heavyPairOmit_measurable : Measurable heavyPairOmit := by
  have h (a : Fin 3) : Measurable (fun q => omittedPairMassSq q a) := by
    apply Continuous.measurable
    unfold omittedPairMassSq invariantMass minkowski nullVec
    fun_prop
  exact Measurable.ite ((measurableSet_le (h 1) (h 0)).inter (measurableSet_le (h 2) (h 0)))
    measurable_const (Measurable.ite (measurableSet_le (h 2) (h 1)) measurable_const measurable_const)

/-- The selected pair has at least one third of the total invariant mass square. -/
theorem heavy_pair_mass_sq (q : Shell 3) :
    invariantMass (total q) ^ 2 / 3 ≤ omittedPairMassSq q (heavyPairOmit q) := by
  rw [← omitted_pair_mass_sq_sum, Fin.sum_univ_three]
  linarith only [heavyPairOmit_max q 0, heavyPairOmit_max q 1, heavyPairOmit_max q 2]

/-- Energy products on the input pair and the selected output pair, both on
the same positive-mass conservation fibre. -/
theorem conserving_heavy_pair_energy (u : FiveShell) :
    let p := u.val.1
    let q := u.val.2
    let σ := heavySlotPermutation (heavyPairOmit q)
    mass u ^ 2 ≤ 4 * (‖p 0‖ * ‖p 1‖) ∧
      mass u ^ 2 ≤ 12 * (‖q (σ 0)‖ * ‖q (σ 1)‖) := by
  intro p q σ
  constructor
  · simpa only [mass, total, Fin.sum_univ_two] using null_pair_mass_sq_le_energy (p 0) (p 1)
  · have hmass : mass u ^ 2 / 3 ≤ omittedPairMassSq q (heavyPairOmit q) := by
      simpa only [mass, u.property.1] using heavy_pair_mass_sq q
    have hupper : omittedPairMassSq q (heavyPairOmit q) ≤ 4 * (‖q (σ 0)‖ * ‖q (σ 1)‖) :=
      null_pair_mass_sq_le_energy (q (σ 0)) (q (σ 1))
    linarith only [hmass, hupper]

/-- Combined inverse energy weights used beside the two-to-three kernel. -/
theorem conserving_heavy_pair_inverse_weight (u : FiveShell) :
    let p := u.val.1
    let q := u.val.2
    let σ := heavySlotPermutation (heavyPairOmit q)
    (Real.sqrt (‖p 0‖ * ‖p 1‖))⁻¹ *
      (Real.sqrt (‖q (σ 0)‖ * ‖q (σ 1)‖))⁻¹ ≤ 4 * Real.sqrt 3 / mass u ^ 2 := by
  intro p q σ
  obtain ⟨hL, hR⟩ := conserving_heavy_pair_energy u
  have hm := mass_pos u
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : mass u / 2 ≤ Real.sqrt (‖p 0‖ * ‖p 1‖) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hL]
  have hb : mass u / (2 * Real.sqrt 3) ≤ Real.sqrt (‖q (σ 0)‖ * ‖q (σ 1)‖) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, h3sq]
    apply (div_le_iff₀ (by norm_num)).mpr
    nlinarith only [hR]
  have ha₀ : 0 < mass u / 2 := by positivity
  have hb₀ : 0 < mass u / (2 * Real.sqrt 3) := by positivity
  have hai := (inv_le_inv₀ (ha₀.trans_le ha) ha₀).mpr ha
  have hbi := (inv_le_inv₀ (hb₀.trans_le hb) hb₀).mpr hb
  calc
    _ ≤ (mass u / 2)⁻¹ * (mass u / (2 * Real.sqrt 3))⁻¹ :=
      mul_le_mul hai hbi (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr ha₀.le)
    _ = _ := by field_simp [hm.ne', h3.ne']; ring


/-- A fixed permutation of the three removal slots preserves the total squared
energy weight. This allows each heavy-pair branch to use the same estimate. -/
theorem ordered_triple_energy_sum_permuted {n : ℕ} (e : Fin n → ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    (∑ a : Fin 3 ↪ Fin n, e (a (σ 0)) * e (a (σ 1))) =
      (∑ a : Fin 3 ↪ Fin n, e (a 0) * e (a 1)) :=
  Fintype.sum_equiv (σ.symm.embeddingCongr (Equiv.refl (Fin n))) _ _ (fun _ => rfl)

/-- Restricting any fixed branch to its selected triples can only decrease the
squared weight. -/
theorem removal_triple_branch_sq_bound {n : ℕ} (p : Shell n) {D : ℝ}
    (hD : (total p).1 ≤ D) (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3 ↪ Fin n)) :
    (∑ a ∈ S, ‖p (a (σ 0))‖ * ‖p (a (σ 1))‖) ≤ ((n - 2 : ℕ) : ℝ) * D ^ 2 := by
  have h := (removal_energy_array_sq_bounds p hD).2
  simp_rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h
  calc
    _ ≤ ∑ a : Fin 3 ↪ Fin n, ‖p (a (σ 0))‖ * ‖p (a (σ 1))‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ = ∑ a : Fin 3 ↪ Fin n, ‖p (a 0)‖ * ‖p (a 1)‖ :=
      ordered_triple_energy_sum_permuted (fun i => ‖p i‖) σ
    _ ≤ _ := h

/-- A choice of heavy pair that varies with the ordered triple still has a
square-root count cost. The factor 3 accounts for the three possible omissions. -/
theorem removal_selected_triple_sq_bound {n : ℕ} (p : Shell n) {D : ℝ}
    (hD : (total p).1 ≤ D) (select : (Fin 3 ↪ Fin n) → Fin 3)
    (S : Finset (Fin 3 ↪ Fin n)) :
    (∑ a ∈ S, ‖p (a (heavySlotPermutation (select a) 0))‖ *
      ‖p (a (heavySlotPermutation (select a) 1))‖) ≤
      3 * (((n - 2 : ℕ) : ℝ) * D ^ 2) := by
  let w (a : Fin 3 ↪ Fin n) (j : Fin 3) :=
    ‖p (a (heavySlotPermutation j 0))‖ * ‖p (a (heavySlotPermutation j 1))‖
  calc
    (∑ a ∈ S, w a (select a)) ≤ ∑ a ∈ S, ∑ j, w a j :=
      Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := w a)
        (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ (select a))
    _ = ∑ j, ∑ a ∈ S, w a j := Finset.sum_comm
    _ ≤ ∑ _ : Fin 3, ((n - 2 : ℕ) : ℝ) * D ^ 2 :=
      Finset.sum_le_sum fun j _ => removal_triple_branch_sq_bound p hD (heavySlotPermutation j) S
    _ = _ := by norm_num


/-- The combined array cost on a two-to-three branch with `n` spectators.
The sector energy cap is `D` on each side. -/
theorem spectator_two_three_energy_weight {n : ℕ} (p : Shell (2 + n)) (q : Shell (3 + n))
    {D : ℝ} (hp : (total p).1 ≤ D) (hq : (total q).1 ≤ D)
    (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3 ↪ Fin (3 + n))) :
    Real.sqrt (∑ a : Fin 2 ↪ Fin (2 + n), ‖p (a 0)‖ * ‖p (a 1)‖) *
      Real.sqrt (∑ a ∈ S, ‖q (a (σ 0))‖ * ‖q (a (σ 1))‖) ≤
        D ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  have h₂ := (removal_energy_array_norm_bounds p hp).1
  have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans h₂
  have hcount : 3 + n - 2 = n + 1 := by omega
  have h₃ := Real.sqrt_le_sqrt (removal_triple_branch_sq_bound q hq σ S)
  rw [hcount, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hD] at h₃
  calc
    _ ≤ D * (Real.sqrt ((n + 1 : ℕ) : ℝ) * D) :=
      mul_le_mul h₂ h₃ (Real.sqrt_nonneg _) hD
    _ = _ := by ring

end QG.Scalar.Scattering
