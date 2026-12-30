import QG.Scalar.BlackHoles.Records.Histories.VacuumColumn

/-! Admissible external occupations in the fixed-total contact sectors. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

theorem contact_freq_pos (t : Schedule F d R s₀) (u : t.Port) : 0 < t.freq u :=
  (t.whole.1 (Set.mem_univ (t.index u))).2.1

private theorem stored_tail_iff {a j r q : ℕ} (hj : 0 < j) (hq : q * j ≤ a) :
    (r < D d R a ∧ q ≤ stored d R a j r) ↔ r < D d R (a - q * j) := by
  have h := Finset.ext_iff.mp (stored_tail d R a j q hj) r
  simpa only [Finset.mem_range, Finset.mem_filter, ite_eq_left hq] using h

/-- An external occupation is admissible exactly when it can spend its energy
and leave the retained label at the resulting level. -/
theorem contact_occupation_iff {a j r k : ℕ} (hj : 0 < j) (hr : r < D d R a) :
    k ≤ stored d R a j r ↔ k * j ≤ a ∧ r < D d R (a - k * j) := by
  constructor
  · intro hk
    have hkj := (Nat.le_div_iff_mul_le hj).mp (hk.trans (stored_le d R a j r))
    exact ⟨hkj, (stored_tail_iff hj hkj).mp ⟨hr, hk⟩⟩
  · rintro ⟨hkj, hk⟩
    exact ((stored_tail_iff hj hkj).mpr hk).2

/-- Every literal incoming level and external occupation give a valid
retained label and external occupation at their combined energy. -/
theorem contact_input_occupation {s j r m : ℕ} (hj : 0 < j) (hr : r < D d R s) :
    r < D d R (s + j * m) ∧ m ≤ stored d R (s + j * m) j r := by
  have ha : m * j ≤ s + j * m := by rw [Nat.mul_comm j m]; omega
  apply (stored_tail_iff hj ha).mpr
  rwa [Nat.mul_comm j m, Nat.add_sub_cancel_right]

/-- Adding the external occupation to the stored occupation recovers the
same total occupation throughout an admissible block. -/
theorem contact_stored_add {a j r m : ℕ} (hj : 0 < j) (hr : r < D d R a)
    (hm : m ≤ stored d R a j r) :
    stored d R (a - m * j) j r + m = stored d R a j r := by
  let s := a - m * j
  obtain ⟨hmj, hrs⟩ := (contact_occupation_iff hj hr).mp hm
  have hs : s + m * j = a := Nat.sub_add_cancel hmj
  have hsplit (q : ℕ) : (q + m) * j = q * j + m * j := Nat.add_mul q m j
  have hshift (q : ℕ) (hq : q * j ≤ s) :
      (q ≤ stored d R s j r) ↔ (q + m ≤ stored d R a j r) := by
    have hqm : (q + m) * j ≤ a := by rw [hsplit, ← hs]; omega
    have heq : a - (q + m) * j = s - q * j := by rw [hsplit, ← hs]; omega
    have hleft := stored_tail_iff (d := d) (R := R) hj hq (r := r)
    have hright := stored_tail_iff (d := d) (R := R) hj hqm (r := r)
    rw [heq] at hright
    exact ⟨fun h => (hright.mpr (hleft.mp ⟨hrs, h⟩)).2,
      fun h => (hleft.mpr (hright.mp ⟨hr, h⟩)).2⟩
  apply le_antisymm
  · exact (hshift _ ((Nat.le_div_iff_mul_le hj).mp (stored_le d R s j r))).mp le_rfl
  · let q := stored d R a j r - m
    have hqm : q + m = stored d R a j r := Nat.sub_add_cancel hm
    have hqma : (q + m) * j ≤ a :=
      (contact_occupation_iff hj hr).mp (by rw [hqm]) |>.1
    have hqs : q * j ≤ s := by rw [hsplit, ← hs] at hqma; omega
    have hq := (hshift q hqs).mpr (by rw [hqm])
    rw [← hqm]
    exact Nat.add_le_add_right hq m

theorem contact_exception_occupation (t : Schedule F d R s₀) (u : t.Port) {a r : ℕ}
    (hr : r < D d R a) (he : exception t u a) :
    stored d R a (t.freq u) r = a := by
  obtain ⟨_, hj, _, hD⟩ := he
  have hr0 : r = 0 := by omega
  subst r
  rw [hj]
  apply le_antisymm
  · simpa using stored_le d R a 1 0
  · apply (contact_occupation_iff Nat.one_pos hr).mpr
    simpa only [Nat.mul_one, Nat.sub_self] using ⟨le_rfl, dim_pos d R 0⟩

end QG.Scalar.Records
