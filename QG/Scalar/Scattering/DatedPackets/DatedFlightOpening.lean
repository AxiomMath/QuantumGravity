import QG.Scalar.Scattering.DatedPackets.DatedFlightCoherent
import QG.Scalar.Scattering.DatedPackets.DatedFlightFreeSplit

/-! The first split is precisely one physical marked opening with the
other singles as spectators. This identity uses no rate for the other
end of a flight. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → H.E)

open private datedFlightSingles_remove from QG.Scalar.Scattering.DatedPackets.DatedFlightSlots
open private datedFlight_power_count from QG.Scalar.Scattering.DatedPackets.DatedFlightCount

private theorem flight_free_exact (A : Finset (Fin n)) (hA : A.card ≤ N)
    (h : realFrameSpace) {m : ℕ} (hm : m = A.card) :
    ⟪orderedPower S m h, datedFlightWeight S T N u r A 0⟫_ℂ =
      ∏ i ∈ A, ⟪orderedPower S 1 h, u i⟫_ℂ := by
  subst m
  rw [← datedFlightWeight_free S T N u r A hA h, orderedPower,
    ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, datedFlight_free_count]

private theorem flight_free_other (A : Finset (Fin n)) (h : realFrameSpace) {m : ℕ}
    (hm : m ≠ A.card) :
    ⟪orderedPower S m h, datedFlightWeight S T N u r A 0⟫_ℂ = 0 := by
  rw [← datedFlight_power_count, ← datedFlight_free_count S T N u r A, orderedCount_count,
    ite_eq_right hm, inner_zero_right]

theorem datedFlight_opening (A : Finset (Fin n)) (hA : A.card ≤ N) (h : realFrameSpace) :
    ⟪orderedPower S (A.card+1) h, datedFlightWeight S T N u r A 1⟫_ℂ =
      datedFlightSingles (fun i => ⟪orderedPower S 1 h, u i⟫_ℂ)
        (fun i => Complex.I * ⟪orderedPower S 2 h, T (r i)⟫_ℂ) A := by
  let U := fun i => ⟪orderedPower S 1 h, u i⟫_ℂ
  let G := fun i => Complex.I * ⟪orderedPower S 2 h, T (r i)⟫_ℂ
  let W := datedFlightWeight S T N u r
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A = ∅
    · subst A
      simp [datedFlightWeight_empty, datedFlightSingles]
    have hp : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ha)
    have hscale : ((A.card+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply mul_left_cancel₀ hscale
    rw [datedFlightWeight_step S T N u r ha 1]
    simp only [one_ne_zero, ite_false, Nat.sub_self]
    rw [datedFlightStep_pair S T N u r _ _ _ hA]
    let B := datedFlightSingles U G A
    have hrest : (∑ i ∈ A, U i * ⟪orderedPower S A.card h, W (A.erase i) 1⟫_ℂ) =
        (A.card - 1 : ℂ) * B := by
      unfold B
      rw [← datedFlightSingles_remove]
      refine sum_congr rfl fun i hi => ?_
      have he := ih _ (erase_ssubset hi) ((card_lt_card (erase_ssubset hi)).le.trans hA)
      rw [card_erase_of_mem hi, Nat.sub_add_cancel hp] at he
      exact congrArg (U i * ·) he
    rw [hrest]
    refine (congrArg ((A.card - 1 : ℂ) * B + ·) (show _ = 2 * B from ?_)).trans ?_
    swap
    · change (A.card - 1 : ℂ) * B + 2 * B = _ * B
      push_cast
      ring
    unfold B datedFlightSingles
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hc := card_erase_of_mem hi
    have hcut := (card_lt_card (erase_ssubset hi)).le.trans hA
    have hz : orderedSplit S 1 A.card (W (A.erase i) 0) = 0 := by
      unfold W
      rw [← orderedSplit_count, ← datedFlight_free_count S T N u r (A.erase i),
        orderedCount_count, ite_eq_right (by omega : 1 + A.card ≠ (A.erase i).card), map_zero]
    rw [ite_eq_right hp.ne', flight_free_exact S T N u r _ hcut h hc.symm, hz,
      inner_zero_right, sub_zero]
    have hz' (l : Fin n) :
        ⟪orderedPower S A.card h, datedFlightWeight S T N u r ((A.erase i).erase l) 0⟫_ℂ = 0 :=
      flight_free_other S T N u r _ h
        ((card_le_card (erase_subset l _)).trans_lt (card_lt_card (erase_ssubset hi))).ne'
    simp only [hz', mul_zero, sum_const_zero, add_zero]
    dsimp only [U, G]
    ring

end QG.Scalar.Scattering
