import QG.Scalar.Scattering.DatedPackets.DatedFlightFirst
import QG.Scalar.Scattering.DatedPackets.FieldJoin

/-! The first opening and join in their sharp occupations, with one explicit spectator. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension

private theorem datedFlight_singleton_sum {α : Type*} (A : Finset α) (hA : A.card = 1)
    (U : α → ℂ) (v : ℂ) : v * (∏ a ∈ A, U a) = ∑ a ∈ A, v * U a := by
  obtain ⟨a, rfl⟩ := card_eq_one.mp hA
  simp only [prod_singleton, sum_singleton]

/-- The joined one-particle vector from a crossed removal and the increasing marked pair. -/
def datedFlightJoinVector {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H)
    (u r : Fin n → H.E) (i l : Fin n) : H.E :=
  (-Complex.I) • (orderedOpening S T).adjoint (orderedPure (r i) (u l)) -
    if l < i then (orderedOpening S T).adjoint (orderedPure (r l) (r i)) else 0

private theorem datedFlightJoinVector_pair {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H)
    (u r : Fin n → H.E) (h : realFrameSpace) (i l : Fin n) :
    ⟪orderedPower S 1 h, datedFlightJoinVector S T u r i l⟫_ℂ = datedFlightJoin S T u r h i l := by
  unfold datedFlightJoinVector datedFlightJoin
  split <;> simp only [inner_sub_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, inner_zero_right, *]

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}

/-- The count-three part on a pair lifts the marked opening with its untouched single. -/
theorem DatedFlightColumns.pair_vector {j : Fin 2 → MarkKind} (D : DatedFlightColumns z S T j)
    (hF : x.F = S.fock c.hbar) (t : ℝ) (g : Fin 2 → Amp) (hg : ∀ i, Amplitude (g i)) :
    let q := fun i => freeFlight t (z.undo (j i) (g i))
    let u := fun i => p.single (q i)
    let r := fun i => p.single (fun k a => datedFlightMark (j i) a * q i k a)
    let d := (Real.sqrt ((2 : ℕ).factorial : ℝ))⁻¹
    orderedCount S 3 (D.C 1 t (invariant c (productLabel g))) =
      (d : ℂ) • ∑ i, ∑ l ∈ univ.erase i,
        Complex.I • (orderedSplit S 2 1).adjoint (orderedPure (T (r i)) (u l)) := by
  intro q u r d
  apply eqByTotal (config_total S)
  intro h
  rw [← orderedCount_adjoint S 3, ContinuousLinearMap.adjoint_inner_right]
  change ⟪orderedPower S 3 h, D.C 1 t (invariant c (productLabel g))⟫_ℂ = _
  have hFirst := (D.first_product hF t g hg h).1
  change _ = (d : ℂ) * datedFlightSingles (fun i => ⟪orderedPower S 1 h, u i⟫_ℂ)
    (fun i => Complex.I * ⟪orderedPower S 2 h, T (r i)⟫_ℂ) univ at hFirst
  rw [hFirst, inner_smul_right]
  apply congrArg ((d : ℂ) * ·)
  simp only [datedFlightSingles, inner_sum, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp, orderedPure_inner]
  refine sum_congr rfl fun i hi => ?_
  have hCard : (univ.erase i).card = 1 := by simp [card_erase_of_mem hi]
  simpa only [mul_assoc] using datedFlight_singleton_sum (univ.erase i) hCard
    (fun l => ⟪orderedPower S 1 h, u l⟫_ℂ) (Complex.I * ⟪orderedPower S 2 h, T (r i)⟫_ℂ)

/-- The count-two part on a triple lifts the marked join with its untouched single. -/
theorem DatedFlightColumns.triple_vector {j : Fin 3 → MarkKind} (D : DatedFlightColumns z S T j)
    (hF : x.F = S.fock c.hbar) (t : ℝ) (g : Fin 3 → Amp) (hg : ∀ i, Amplitude (g i)) :
    let q := fun i => freeFlight t (z.undo (j i) (g i))
    let u := fun i => p.single (q i)
    let r := fun i => p.single (fun k a => datedFlightMark (j i) a * q i k a)
    let d := (Real.sqrt ((3 : ℕ).factorial : ℝ))⁻¹
    orderedCount S 2 (D.C 1 t (invariant c (productLabel g))) =
      (d : ℂ) • ∑ i, ∑ l ∈ univ.erase i, ∑ b ∈ (univ.erase i).erase l,
        (orderedSplit S 1 1).adjoint (orderedPure (datedFlightJoinVector S T u r i l) (u b)) := by
  intro q u r d
  apply eqByTotal (config_total S)
  intro h
  rw [← orderedCount_adjoint S 2, ContinuousLinearMap.adjoint_inner_right]
  change ⟪orderedPower S 2 h, D.C 1 t (invariant c (productLabel g))⟫_ℂ = _
  have hFirst := (D.first_product hF t g hg h).2
  change _ = (d : ℂ) * datedFlightPairs (fun i => ⟪orderedPower S 1 h, u i⟫_ℂ)
    (datedFlightJoin S T u r h) univ at hFirst
  rw [hFirst, inner_smul_right]
  apply congrArg ((d : ℂ) * ·)
  simp only [datedFlightPairs, datedFlightSingles, inner_sum,
    ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp, orderedPure_inner,
    datedFlightJoinVector_pair]
  refine sum_congr rfl fun i hi => sum_congr rfl fun l hl => ?_
  have hCard : ((univ.erase i).erase l).card = 1 := by simp [card_erase_of_mem hl, card_erase_of_mem hi]
  exact datedFlight_singleton_sum ((univ.erase i).erase l) hCard
    (fun b => ⟪orderedPower S 1 h, u b⟫_ℂ) (datedFlightJoin S T u r h i l)

end QG.Scalar.Scattering
