import QG.Scalar.Scattering.DatedPackets.DatedFlightWeights

/-! A distinguished single or ordered pair in a finite external label set.
A free removal can use exactly the other slots. -/

noncomputable section

open Finset

namespace QG.Scalar.Scattering
variable {n : ℕ}

def datedFlightSingles (U H : Fin n → ℂ) (A : Finset (Fin n)) : ℂ :=
  ∑ i ∈ A, H i * ∏ l ∈ A.erase i, U l

def datedFlightPairs (U : Fin n → ℂ) (J : Fin n → Fin n → ℂ) (A : Finset (Fin n)) : ℂ :=
  ∑ i ∈ A, datedFlightSingles U (J i) (A.erase i)

private theorem flight_swap (A : Finset (Fin n)) (g : Fin n → Fin n → ℂ) :
    (∑ i ∈ A, ∑ l ∈ A.erase i, g i l) = ∑ l ∈ A, ∑ i ∈ A.erase l, g i l := by
  simp only [← filter_ne', sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => if_congr ne_comm rfl rfl

private theorem datedFlightSingles_remove (U H : Fin n → ℂ) (A : Finset (Fin n)) :
    (∑ i ∈ A, U i * datedFlightSingles U H (A.erase i)) =
      (A.card - 1 : ℂ) * datedFlightSingles U H A := by
  simp only [datedFlightSingles, mul_sum]
  rw [flight_swap]
  refine sum_congr rfl fun l hl => ?_
  calc
    _ = ∑ _i ∈ A.erase l, H l * ∏ k ∈ A.erase l, U k := by
      refine sum_congr rfl fun i hi => ?_
      rw [erase_right_comm, mul_left_comm, mul_prod_erase _ U hi]
    _ = _ := by
      have hpos := card_pos.mpr (show A.Nonempty from ⟨l,hl⟩)
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hl, Nat.cast_sub hpos, Nat.cast_one]

private theorem datedFlightPairs_remove (U : Fin n → ℂ) (J : Fin n → Fin n → ℂ)
    (A : Finset (Fin n)) :
    (∑ i ∈ A, U i * datedFlightPairs U J (A.erase i)) =
      (A.card - 2 : ℂ) * datedFlightPairs U J A := by
  simp only [datedFlightPairs, mul_sum]
  rw [flight_swap]
  refine sum_congr rfl fun l hl => ?_
  simp_rw [erase_right_comm (b := l)]
  rw [datedFlightSingles_remove, card_erase_of_mem hl, Nat.cast_sub
    (card_pos.mpr (show A.Nonempty from ⟨l,hl⟩)), Nat.cast_one]
  ring

end QG.Scalar.Scattering
