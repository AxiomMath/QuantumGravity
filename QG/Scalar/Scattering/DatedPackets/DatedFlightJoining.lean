import QG.Scalar.Scattering.DatedPackets.DatedFlightOpening

/-! The first shear join. Both orders of the crossed single removal
contribute, and the increasing-pair term occurs exactly once. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → H.E)

open private datedFlightPairs_remove from QG.Scalar.Scattering.DatedPackets.DatedFlightSlots
open private datedFlight_power_count from QG.Scalar.Scattering.DatedPackets.DatedFlightCount
open private flight_free_exact flight_free_other from QG.Scalar.Scattering.DatedPackets.DatedFlightOpening

def datedFlightJoin (h : realFrameSpace) (i l : Fin n) : ℂ :=
  let e := orderedOpening S T (orderedPower S 1 h)
  (-Complex.I) * ⟪e, orderedPure (r i) (u l)⟫_ℂ -
    if l < i then ⟪e, orderedPure (r l) (r i)⟫_ℂ else 0

private theorem flight_join_step (hu : ∀ i, orderedCount S 1 (u i) = u i)
    {A : Finset (Fin n)} (hA : A.card ≤ N) {m : ℕ} (hm : A.card = m+2)
    (h : realFrameSpace) (i : Fin n) (hi : i ∈ A) :
    let W := datedFlightWeight S T N u r
    let P := fun k => orderedPower S k h
    let Λ := orderedOpening S T
    Complex.I * ((if m = 0 then 0 else
        2 * ⟪P 2, T (r i)⟫_ℂ * ⟪P (m-1), W (A.erase i) 0⟫_ℂ) -
          ⟪orderedPure ((orderedInsert (r i)).adjoint (Λ (P 1))) (P m),
            orderedSplit S 1 m (W (A.erase i) 0)⟫_ℂ) +
        (∑ l ∈ A.filter (· < i),
          -⟪Λ (P 1), orderedPure (r l) (r i)⟫_ℂ * ⟪P m, W ((A.erase i).erase l) 0⟫_ℂ) =
      datedFlightSingles (fun l => ⟪P 1, u l⟫_ℂ) (datedFlightJoin S T u r h i) (A.erase i) := by
  dsimp only
  have hc : (A.erase i).card = m+1 := by rw [card_erase_of_mem hi]; omega
  have hcut := (card_lt_card (erase_ssubset hi)).le.trans hA
  have hfilter : A.filter (· < i) = (A.erase i).filter (· < i) := by
    ext l
    simp only [mem_filter, mem_erase]
    exact ⟨fun hl => ⟨⟨hl.2.ne,hl.1⟩,hl.2⟩, fun hl => ⟨hl.1.2,hl.2⟩⟩
  rw [flight_free_other S T N u r _ h (by omega : m-1 ≠ (A.erase i).card),
    mul_zero, ite_self, zero_sub, mul_neg, datedFlight_free_split S T N u r hu _ hcut hc h,
    hfilter, sum_filter, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl' : ((A.erase i).erase l).card = m := by rw [card_erase_of_mem hl]; omega
  rw [flight_free_exact S T N u r _ ((card_lt_card (erase_ssubset hl)).le.trans hcut) h hl'.symm,
    ContinuousLinearMap.adjoint_inner_left, orderedInsert_apply]
  unfold datedFlightJoin
  split <;> ring

set_option maxHeartbeats 500000 in
theorem datedFlight_joining (hu : ∀ i, orderedCount S 1 (u i) = u i)
    (A : Finset (Fin n)) (hA : A.card ≤ N) (h : realFrameSpace) :
    ⟪orderedPower S (A.card-1) h, datedFlightWeight S T N u r A 1⟫_ℂ =
      datedFlightPairs (fun i => ⟪orderedPower S 1 h, u i⟫_ℂ) (datedFlightJoin S T u r h) A := by
  let U := fun i => ⟪orderedPower S 1 h, u i⟫_ℂ
  let J := datedFlightJoin S T u r h
  let W := datedFlightWeight S T N u r
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A = ∅
    · subst A
      simp [datedFlightWeight_empty, datedFlightPairs]
    have hp : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ha)
    by_cases hsingle : A.card = 1
    · have hz : orderedCount S 0 (W A 1) = 0 := by
        by_contra hne
        exact lt_irrefl _ ((datedFlightWeight_count S T N u r A 1 0 hne).1 ha)
      rw [hsingle, Nat.sub_self, ← datedFlight_power_count, hz, inner_zero_right]
      symm
      refine sum_eq_zero fun i hi => ?_
      have he : A.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hi, hsingle])
      rw [he, datedFlightSingles, sum_empty]
    let m := A.card - 2
    have hm : A.card = m + 2 := by dsimp only [m]; omega
    have hm' : A.card - 1 = m+1 := by omega
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m+1 : ℕ) : ℂ) ≠ 0)
    rw [hm', datedFlightWeight_step S T N u r ha 1]
    simp only [one_ne_zero, ite_false, Nat.sub_self]
    rw [datedFlightStep_pair S T N u r _ _ _ (by omega : m ≤ N)]
    let B := datedFlightPairs U J A
    have hrest : (∑ i ∈ A, U i * ⟪orderedPower S m h, W (A.erase i) 1⟫_ℂ) =
        (A.card - 2 : ℂ) * B := by
      unfold B
      rw [← datedFlightPairs_remove]
      refine sum_congr rfl fun i hi => ?_
      have he := ih _ (erase_ssubset hi) ((card_lt_card (erase_ssubset hi)).le.trans hA)
      rw [show (A.erase i).card - 1 = m by rw [card_erase_of_mem hi]; omega] at he
      exact congrArg (U i * ·) he
    rw [hrest]
    refine (congrArg ((A.card - 2 : ℂ) * B + ·) (show _ = B from ?_)).trans ?_
    · exact sum_congr rfl fun i hi => flight_join_step S T N u r hu hA hm h i hi
    · change (A.card - 2 : ℂ) * B + B = _ * B
      rw [hm]
      push_cast
      ring

end QG.Scalar.Scattering
