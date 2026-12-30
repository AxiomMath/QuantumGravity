import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedSlots

/-! Reversing a polarization swaps its chosen ordered tail labels.
The two quadratic pairs keep their first two slots. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering

variable {n : ℕ} (ε : Fin n → Bool)

private def reversedTrialSigns (ε : Fin n → Bool) : Fin n → Bool := fun j => !(ε j)

/-- The outgoing tail of the conjugated form is the incoming tail of
the original form with the exact label change between their orders. -/
def trialReverseNegativeSlots :
    Fin (Fintype.card (TrialNegativeSlots (reversedTrialSigns ε))) ≃
      Fin (Fintype.card (TrialPositiveSlots ε)) :=
  (Fintype.equivFin (TrialNegativeSlots (reversedTrialSigns ε))).symm.trans
    ((Equiv.subtypeEquivRight fun j => by cases h : ε j <;> simp [reversedTrialSigns, h]).trans
      (Fintype.equivFin (TrialPositiveSlots ε)))

/-- The incoming tail of the conjugated form is the outgoing tail of
the original form with its exact label change. -/
def trialReversePositiveSlots :
    Fin (Fintype.card (TrialPositiveSlots (reversedTrialSigns ε))) ≃
      Fin (Fintype.card (TrialNegativeSlots ε)) :=
  (Fintype.equivFin (TrialPositiveSlots (reversedTrialSigns ε))).symm.trans
    ((Equiv.subtypeEquivRight fun j => by cases h : ε j <;> simp [reversedTrialSigns, h]).trans
      (Fintype.equivFin (TrialNegativeSlots ε)))

theorem trialSignedSlots_reverse_negative (j : Fin (Fintype.card (TrialNegativeSlots (reversedTrialSigns ε)))) :
    trialSignedSlots (reversedTrialSigns ε) (Sum.inl j) =
      trialSignedSlots ε (Sum.inr (trialReverseNegativeSlots ε j)) := by
  simp [trialSignedSlots, trialReverseNegativeSlots, Equiv.sumCompl]

theorem trialSignedSlots_reverse_positive (j : Fin (Fintype.card (TrialPositiveSlots (reversedTrialSigns ε)))) :
    trialSignedSlots (reversedTrialSigns ε) (Sum.inr j) =
      trialSignedSlots ε (Sum.inl (trialReversePositiveSlots ε j)) := by
  simp [trialSignedSlots, trialReversePositiveSlots, Equiv.sumCompl]

/-- Relabel an ordered tail after retaining each of the two leading
quadratic legs in its original position. -/
def trialRelabelTail {a b : ℕ} (e : Fin a ≃ Fin b) : Fin (a+2) ≃ Fin (b+2) where
  toFun := Fin.cases 0 (Fin.cases 1 fun j => (e j).succ.succ)
  invFun := Fin.cases 0 (Fin.cases 1 fun j => (e.symm j).succ.succ)
  left_inv j := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
    · rfl
    · rfl
    · simp
  right_inv j := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
    · rfl
    · rfl
    · simp

@[simp] theorem trialRelabelTail_zero {a b : ℕ} (e : Fin a ≃ Fin b) :
    trialRelabelTail e 0 = 0 := rfl

@[simp] theorem trialRelabelTail_one {a b : ℕ} (e : Fin a ≃ Fin b) :
    trialRelabelTail e 1 = 1 := rfl

@[simp] theorem trialRelabelTail_succ_succ {a b : ℕ} (e : Fin a ≃ Fin b) (j : Fin a) :
    trialRelabelTail e j.succ.succ = (e j).succ.succ := rfl

/-- The conjugated polarization consumes exactly the same original
Taylor arguments after exchanging and relabelling the two tails. -/
theorem trialSignedTail_reverse {α : Type*}
    (k : Fin (Fintype.card (TrialNegativeSlots ε)+2) → α)
    (l : Fin (Fintype.card (TrialPositiveSlots ε)+2) → α) :
    trialSignedTail (reversedTrialSigns ε)
        (l ∘ trialRelabelTail (trialReverseNegativeSlots ε))
        (k ∘ trialRelabelTail (trialReversePositiveSlots ε)) =
      trialSignedTail ε k l := by
  funext j
  obtain ⟨u, rfl⟩ := (trialSignedSlots (reversedTrialSigns ε)).surjective j
  cases u with
  | inl u =>
      have h := trialSignedSlots_reverse_negative ε u
      conv_rhs => rw [h]
      simp only [trialSignedTail, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, trialRelabelTail_succ_succ]
  | inr u =>
      have h := trialSignedSlots_reverse_positive ε u
      conv_rhs => rw [h]
      simp only [trialSignedTail, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl,
        Function.comp_apply, trialRelabelTail_succ_succ]

end QG.Scalar.Scattering
