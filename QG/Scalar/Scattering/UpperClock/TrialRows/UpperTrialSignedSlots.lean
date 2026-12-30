import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

/-! Ordering the polarized Taylor slots by their creation and
annihilation signs. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

variable {n : ℕ} (ε : Fin n → Bool)

abbrev TrialNegativeSlots := {i : Fin n // ε i = false}
abbrev TrialPositiveSlots := {i : Fin n // ε i ≠ false}

/-- Every polarization has a finite ordered list on each side. -/
def trialSignedSlots : Fin (Fintype.card (TrialNegativeSlots ε)) ⊕
    Fin (Fintype.card (TrialPositiveSlots ε)) ≃ Fin n :=
  ((Fintype.equivFin (TrialNegativeSlots ε)).symm.sumCongr
    (Fintype.equivFin (TrialPositiveSlots ε)).symm).trans
      (Equiv.sumCompl fun i => ε i = false)

theorem trialSignedSlots_negative (i : Fin (Fintype.card (TrialNegativeSlots ε))) :
    ε (trialSignedSlots ε (Sum.inl i)) = false :=
  ((Fintype.equivFin (TrialNegativeSlots ε)).symm i).2

theorem trialSignedSlots_positive (i : Fin (Fintype.card (TrialPositiveSlots ε))) :
    ε (trialSignedSlots ε (Sum.inr i)) = true :=
  Bool.eq_true_of_not_eq_false ((Fintype.equivFin (TrialPositiveSlots ε)).symm i).2

/-- The two norm squares add two legs on each side of each polarized
Taylor term. The remaining legs keep the original form's order. -/
def trialSignedTail {α : Type*}
    (u : Fin (Fintype.card (TrialNegativeSlots ε) + 2) → α)
    (v : Fin (Fintype.card (TrialPositiveSlots ε) + 2) → α) : Fin n → α :=
  fun i => Sum.elim (fun j => u j.succ.succ) (fun j => v j.succ.succ) ((trialSignedSlots ε).symm i)

theorem trialSignedTail_sum
    (u : Shell (Fintype.card (TrialNegativeSlots ε) + 2))
    (v : Shell (Fintype.card (TrialPositiveSlots ε) + 2)) :
    (∑ i, if ε i then trialSignedTail ε u v i else -trialSignedTail ε u v i) =
      (∑ j : Fin (Fintype.card (TrialPositiveSlots ε)), v j.succ.succ) -
        ∑ j : Fin (Fintype.card (TrialNegativeSlots ε)), u j.succ.succ := by
  let e := trialSignedSlots ε
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [e, trialSignedTail, trialSignedSlots_negative, trialSignedSlots_positive,
    ← Finset.sum_neg_distrib, sub_eq_neg_add]

/-- The full signed phase transports exactly the incoming total
minus the outgoing total, including both extra conjugate pairs. -/
theorem trialSignedTail_full_sum
    (u : Shell (Fintype.card (TrialNegativeSlots ε) + 2))
    (v : Shell (Fintype.card (TrialPositiveSlots ε) + 2)) :
    ((v 0 - u 0) + (v 1 - u 1)) +
      (∑ i, if ε i then trialSignedTail ε u v i else -trialSignedTail ε u v i) =
        (∑ j, v j) - ∑ j, u j := by
  rw [trialSignedTail_sum]
  simp only [Fin.sum_univ_succ]
  rw [show (0 : Fin (Fintype.card (TrialPositiveSlots ε) + 1)).succ = 1 from rfl,
    show (0 : Fin (Fintype.card (TrialNegativeSlots ε) + 1)).succ = 1 from rfl]
  abel

end QG.Scalar.Scattering
