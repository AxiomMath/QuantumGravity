import QG.Scalar.BlackHoles.Records.Histories.Drift

/-! Frozen thermal drift on one actual schedule round and its truncation error. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The actual port at a given round and slot, with slots varying fastest. -/
def thermalRoundPort (r : Fin t.rounds) (i : Fin t.slots) : t.Port :=
  finCongr (Nat.mul_comm t.rounds t.slots) (finProdFinEquiv (r, i))

@[simp] theorem thermalRoundPort_val (r : Fin t.rounds) (i : Fin t.slots) :
    (thermalRoundPort t r i).val = i.val + t.slots * r.val := rfl

theorem thermalRoundPort_index (r : Fin t.rounds) (i : Fin t.slots) :
    t.index (thermalRoundPort t r i) = i := by
  apply Fin.ext
  change (i.val + t.slots * r.val) % t.slots = i.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- The unscaled thermal drift contribution of a port with the mass fraction frozen at `x`. -/
def frozenThermalContact (x : ℝ) (u : t.Port) : ℝ :=
  -(d.δ * (t.freq u : ℝ)) * nThermal d F x (t.lineAt u) (t.freq u - 1)

theorem thermalSlots_sum (f : ModeIndex → ℕ → ℝ) :
    (∑ i : Fin t.slots, f (t.line i) (t.j i - 1)) =
      ∑ a ∈ d.list, ∑ j ∈ Finset.range (jMax d R), f a j := by
  let g (p : ModeIndex × ℕ) := f p.1 (p.2 - 1)
  have hslot : (∑ i : Fin t.slots, f (t.line i) (t.j i - 1)) =
      ∑ p ∈ d.list ×ˢ Finset.Icc 1 (jMax d R), g p := by
    refine Finset.sum_bij (fun i _ => (t.line i, t.j i)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      have h := t.whole.mapsTo (Set.mem_univ i)
      exact Finset.mem_product.mpr ⟨h.1, Finset.mem_Icc.mpr h.2⟩
    · intro i _ j _ h
      exact t.whole.injOn (Set.mem_univ i) (Set.mem_univ j) h
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      obtain ⟨i, _, hi⟩ := t.whole.surjOn
        (show p ∈ (d.list : Set ModeIndex) ×ˢ Set.Icc 1 (jMax d R) from
          ⟨hp'.1, Finset.mem_Icc.mp hp'.2⟩)
      exact ⟨i, Finset.mem_univ _, hi⟩
  rw [hslot, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.Ico_succ_right_eq_Icc]
  change (∑ j ∈ Finset.Ico 1 (jMax d R + 1), g (a, j)) = _
  rw [Finset.sum_Ico_eq_sum_range (fun j => g (a, j)), Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [g, Nat.add_comm 1 j, Nat.add_sub_cancel]

theorem thermalSlots_sum_le (M : ℕ → ℝ) (hM : Summable M) (hM₀ : ∀ j, 0 ≤ M j) :
    (∑ i : Fin t.slots, M (t.j i - 1)) ≤ (d.list.card : ℝ) * ∑' j, M j := by
  rw [thermalSlots_sum t (fun _ j => M j), Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hM.sum_le_tsum _ (fun j _ => hM₀ j)) (Nat.cast_nonneg _)

/-- Each slot occurs once per round in the full port menu. -/
theorem thermalPorts_sum (f : ModeIndex → ℕ → ℝ) :
    (∑ u : t.Port, f (t.lineAt u) (t.freq u - 1)) =
      (t.rounds : ℝ) * ∑ a ∈ d.list, ∑ j ∈ Finset.range (jMax d R), f a j := by
  let e : Fin t.rounds × Fin t.slots ≃ t.Port :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm t.rounds t.slots))
  rw [← e.sum_comp (fun u => f (t.lineAt u) (t.freq u - 1)), Fintype.sum_prod_type]
  change (∑ r : Fin t.rounds, ∑ i : Fin t.slots,
    f (t.lineAt (thermalRoundPort t r i)) (t.freq (thermalRoundPort t r i) - 1)) = _
  simp only [Schedule.lineAt, Schedule.freq, thermalRoundPort_index, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, thermalSlots_sum]

theorem thermalSlots_card : t.slots = d.list.card * jMax d R := by
  have h := thermalSlots_sum t (fun _ _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.card_range] at h
  exact_mod_cast h

theorem frozenThermalRound_eq (x : ℝ) (r : Fin t.rounds) :
    (∑ i : Fin t.slots, frozenThermalContact t x (thermalRoundPort t r i)) =
      ∑ a ∈ d.list, ∑ j ∈ Finset.range (jMax d R),
        -(d.δ * ((j : ℝ) + 1)) * nThermal d F x a j := by
  rw [← thermalSlots_sum t (fun a j => -(d.δ * ((j : ℝ) + 1)) * nThermal d F x a j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (t.whole.mapsTo (Set.mem_univ i)).2.1
  simp only [frozenThermalContact, Schedule.freq, Schedule.lineAt, thermalRoundPort_index]
  rw [Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]

/-- A summable majorant controls the omitted thermal frequencies uniformly
on every positive mass half-line, hence on its compact subintervals. -/
theorem frozenThermalRound_drift_error {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ M : ℕ → ℝ, Summable M ∧ (∀ j, 0 ≤ M j) ∧
      ∀ (r : Fin t.rounds) {x : ℝ}, x₀ ≤ x →
        |(∑ i : Fin t.slots, frozenThermalContact t x (thermalRoundPort t r i)) -
          (-(τ₀ d) * drift d F x)| ≤
          (d.list.card : ℝ) * ∑' j : ℕ, M (j + jMax d R) := by
  obtain ⟨M, hM, hbound⟩ := drift_series_uniform d F hx₀
  have hM₀ (j : ℕ) : 0 ≤ M j := (norm_nonneg _).trans (hbound monopole j le_rfl)
  refine ⟨M, hM, hM₀, ?_⟩
  intro r x hx
  let n := jMax d R
  let f (a : ModeIndex) (j : ℕ) := ((j : ℝ) + 1) * d.δ * nThermal d F x a j
  have htailM : Summable (fun j => M (j + n)) := (summable_nat_add_iff n).mpr hM
  have hline (a : ModeIndex) :
      |(∑' j : ℕ, f a j) - ∑ j ∈ Finset.range n, f a j| ≤ ∑' j : ℕ, M (j + n) := by
    have hsum := drift_summable d F (hx₀.trans_le hx) a
    have htail : Summable (fun j => ‖f a (j + n)‖) :=
      htailM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbound a (j + n) hx)
    rw [← hsum.sum_add_tsum_nat_add n, add_sub_cancel_left]
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm htail).trans (htail.tsum_le_tsum (fun j => hbound a (j + n) hx) htailM)
  have hτ : τ₀ d ≠ 0 := by
    have hδ := d.positive.2.1
    have hv := d.positive.2.2.2.2.1.1
    unfold τ₀
    positivity
  have hthermal : -(τ₀ d) * drift d F x = -(∑ a ∈ d.list, ∑' j : ℕ, f a j) := by
    change -(τ₀ d) * ((∑ a ∈ d.list, ∑' j : ℕ, f a j) / τ₀ d) = _
    rw [neg_mul, ← mul_div_assoc, mul_comm (τ₀ d), mul_div_cancel_right₀ _ hτ]
  rw [frozenThermalRound_eq, hthermal]
  have hfinite : (∑ a ∈ d.list, ∑ j ∈ Finset.range n,
      -(d.δ * ((j : ℝ) + 1)) * nThermal d F x a j) =
      -(∑ a ∈ d.list, ∑ j ∈ Finset.range n, f a j) := by
    simp only [f, neg_mul, Finset.sum_neg_distrib, mul_comm d.δ]
  rw [hfinite, neg_sub_neg, ← Finset.sum_sub_distrib]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hline a)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])


end QG.Scalar.Records
