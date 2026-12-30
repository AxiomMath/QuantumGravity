import QG.Scalar.Scattering.DatedPackets.DatedFlightWeights
import QG.Scalar.Scattering.DatedPackets.DatedFlightCount

/-! Occupation bounds and parity for the weight-graded ordered recurrence. -/

noncomputable section
open Finset

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → H.E)

private theorem datedFlight_insert_input_ne (m : ℕ) (a b : H.E)
    (h : orderedCount S (m+1) (orderedRecover S N (orderedInsert a b)) ≠ 0) :
    orderedCount S m b ≠ 0 := by
  intro hb
  apply h
  rw [orderedInsert_apply, datedFlight_count_pure, ← orderedInsert_apply, hb,
    map_zero, map_zero, map_zero]

/-- A nonzero occupation at weight `k` lies within `k` of the subset
cardinality with the prescribed parity. Every nonempty subset has zero vacuum
projection. -/
theorem datedFlightWeight_count (A : Finset (Fin n)) (k m : ℕ)
    (h : orderedCount S m (datedFlightWeight S T N u r A k) ≠ 0) :
    (A ≠ ∅ → 0 < m) ∧ m ≤ A.card + k ∧ A.card ≤ m + k ∧
      (m + k) % 2 = A.card % 2 := by
  classical
  induction A using Finset.strongInductionOn generalizing k m with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      by_cases hk : k = 0
      · subst k
        by_cases hm : m = 0
        · subst m
          simp
        · exfalso
          apply h
          rw [datedFlightWeight_empty, ite_eq_left rfl, ← orderedPower_zero S (0 : realFrameSpace),
            orderedPower, orderedCount_count, ite_eq_right hm]
      · simp only [datedFlightWeight_empty, ite_eq_right hk, map_zero] at h
        exact (h rfl).elim
    rw [datedFlightWeight_step S T N u r hA, datedFlightStep] at h
    cases m with
    | zero => exact (h (datedFlight_count_zero S N _)).elim
    | succ m =>
      refine ⟨fun _ => Nat.succ_pos _, ?_⟩
      by_contra hcount
      apply h
      simp only [map_sum, map_add]
      apply sum_eq_zero
      intro i hi
      have hcard := card_erase_add_one hi
      have hfree : orderedCount S (m+1) (orderedRecover S N
          (orderedInsert (u i) (datedFlightWeight S T N u r (A.erase i) k))) = 0 := by
        by_contra hne
        have hi' := (ih _ (erase_ssubset hi) k m (datedFlight_insert_input_ne S N m _ _ hne)).2
        exact hcount (by omega)
      have hcross : orderedCount S (m+1) (orderedRecover S N
          ((Complex.I • orderedCrossing S T N) (orderedInsert (r i)
            (if k = 0 then 0 else datedFlightWeight S T N u r (A.erase i) (k-1))))) = 0 := by
        by_cases hk : k = 0
        · simp only [ite_eq_left hk, map_zero]
        rw [ite_eq_right hk, smul_apply, map_smul, map_smul, orderedInsert_apply]
        have hzero (l : ℕ) (hl : l = m+1 ∨ l+2 = m+1) :
            orderedCount S l (datedFlightWeight S T N u r (A.erase i) (k-1)) = 0 := by
          by_contra hne
          have hi' := (ih _ (erase_ssubset hi) (k-1) l hne).2
          exact hcount (by omega)
        rw [datedFlight_count_crossing S T N (m+1) _ _ (hzero _ (.inl rfl))
          (fun hm => hzero _ (.inr (by omega))), smul_zero]
      rw [hfree, hcross, add_zero, zero_add]
      apply sum_eq_zero
      intro j hj
      by_cases hk : k = 0
      · simp only [ite_eq_left hk, map_zero]
      rw [ite_eq_right hk]
      by_contra hne
      have hinput := datedFlight_insert_input_ne S N m _ _ hne
      obtain ⟨hjA, hjlt⟩ := mem_filter.mp hj
      have hcard' := card_erase_add_one (mem_erase.mpr ⟨ne_of_lt hjlt, hjA⟩ :
        j ∈ A.erase i)
      have hsub := Finset.ssubset_of_subset_of_ssubset (erase_subset j (A.erase i)) (erase_ssubset hi)
      have hi' := (ih _ hsub (k-1) m hinput).2
      exact hcount (by omega)

end QG.Scalar.Scattering
