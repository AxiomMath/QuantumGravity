import QG.Scalar.Scattering.Products.OrderedColumns
import QG.Scalar.Scattering.Products.OrderedFree

/-! The exact grading of the vacuum-divided ordered recursion by the
number of shear vertices. The unmarked single keeps the degree, both
the crossed term and the increasing-pair term add one. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {n : ℕ} (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → H.E)

def datedFlightStep (b d : Finset (Fin n) → H.E) (A : Finset (Fin n)) : H.E :=
  orderedRecover S N (∑ i ∈ A, (orderedInsert (u i) (b (A.erase i)) +
    (Complex.I • orderedCrossing S T N) (orderedInsert (r i) (d (A.erase i))) +
    ∑ j ∈ A.filter (· < i),
      orderedInsert ((-(orderedOpening S T).adjoint) (orderedPure (r j) (r i)))
        (d ((A.erase i).erase j))))

private theorem datedFlightStep_congr {A : Finset (Fin n)}
    {b d b' d' : Finset (Fin n) → H.E}
    (hb : ∀ U ⊂ A, b U = b' U) (hd : ∀ U ⊂ A, d U = d' U) :
    datedFlightStep S T N u r b d A = datedFlightStep S T N u r b' d' A := by
  unfold datedFlightStep
  apply congrArg (orderedRecover S N)
  refine sum_congr rfl fun i hi => ?_
  rw [hb _ (erase_ssubset hi), hd _ (erase_ssubset hi)]
  congr 1
  exact sum_congr rfl fun j _ => by
    rw [hd _ (Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset hi))]

private def datedFlightRec (A : Finset (Fin n))
    (prev : ∀ U ⊂ A, ℕ → H.E) (k : ℕ) : H.E :=
  if A = ∅ then if k = 0 then S.vac else 0
  else
    let B := fun U l => if h : U ⊂ A then prev U h l else 0
    datedFlightStep S T N u r (fun U => B U k)
      (fun U => if k = 0 then 0 else B U (k-1)) A

/-- Coefficient of the k-fold shear before the factorial and field identification. -/
def datedFlightWeight : Finset (Fin n) → ℕ → H.E :=
  Finset.strongInduction (datedFlightRec S T N u r)

theorem datedFlightWeight_empty (k : ℕ) :
    datedFlightWeight S T N u r ∅ k = if k = 0 then S.vac else 0 := by
  unfold datedFlightWeight
  rw [Finset.strongInduction_eq]
  simp only [datedFlightRec, ite_true]

theorem datedFlightWeight_step {A : Finset (Fin n)} (hA : A ≠ ∅) (k : ℕ) :
    datedFlightWeight S T N u r A k =
      datedFlightStep S T N u r (fun U => datedFlightWeight S T N u r U k)
        (fun U => if k = 0 then 0 else datedFlightWeight S T N u r U (k-1)) A := by
  unfold datedFlightWeight
  rw [Finset.strongInduction_eq]
  simp only [datedFlightRec, ite_eq_right hA]
  apply datedFlightStep_congr
  · intro U hU
    rw [dite_eq_left hU]
  · intro U hU
    rw [dite_eq_left hU]

theorem datedFlightWeight_support (A : Finset (Fin n)) (k : ℕ) (hk : A.card < k) :
    datedFlightWeight S T N u r A k = 0 := by
  induction A using Finset.strongInductionOn generalizing k with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      rw [datedFlightWeight_empty, ite_eq_right (by omega)]
    rw [datedFlightWeight_step S T N u r hA]
    have hb (U : Finset (Fin n)) (hU : U ⊂ A) : datedFlightWeight S T N u r U k = 0 :=
      ih U hU k ((card_lt_card hU).trans hk)
    have hd (U : Finset (Fin n)) (hU : U ⊂ A) :
        (if k = 0 then 0 else datedFlightWeight S T N u r U (k-1)) = 0 := by
      rw [ite_eq_right (by omega), ih U hU _ (by have := card_lt_card hU; omega)]
    rw [datedFlightStep_congr S T N u r (b' := fun _ => 0) (d' := fun _ => 0) hb hd]
    simp only [datedFlightStep, map_zero, add_zero, sum_const_zero]

/-- The coefficient of degree zero is the free ordered product. -/
theorem datedFlightWeight_free (A : Finset (Fin n)) (hA : A.card ≤ N)
    (h : realFrameSpace) :
    ⟪S.expVec (configuration h), datedFlightWeight S T N u r A 0⟫_ℂ =
      ∏ i ∈ A, ⟪orderedPower S 1 h, u i⟫_ℂ := by
  obtain ⟨b,h0,hb,hpair⟩ := exists_orderedFree S N u
  suffices he : ∀ U, datedFlightWeight S T N u r U 0 = b U by
    rw [he, hpair A hA]
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hU : U = ∅
    · subst U
      rw [datedFlightWeight_empty, ite_eq_left rfl, h0]
    rw [datedFlightWeight_step S T N u r hU, hb U hU]
    simp only [datedFlightStep, ite_true, map_zero, sum_const_zero, add_zero]
    apply congrArg (orderedRecover S N)
    exact sum_congr rfl fun i hi => by rw [ih _ (erase_ssubset hi), orderedInsert_apply]

end QG.Scalar.Scattering
