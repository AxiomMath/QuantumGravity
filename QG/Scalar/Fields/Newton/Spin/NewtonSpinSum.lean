import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

/-! The finite spin sums of the two quadratic pairs and the signed Taylor slots. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Scattering

set_option autoImplicit false

/-- Summing the signed spin assignments separates the two quadratic pairs.
The remaining sum inserts the summed spin column in every Taylor slot. -/
theorem newton_spin_sum {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n)
    (U V : Component → Component → ℂ) (W : Component → TrialColumnSpace) :
    (∑ d : Spins (Fintype.card (TrialNegativeSlots ε) + 2),
      ∑ e : Spins (Fintype.card (TrialPositiveSlots ε) + 2),
        U (d 0) (e 0) * V (d 1) (e 1) * A (fun j => W (trialSignedTail ε d e j))) =
      (∑ a, ∑ b, U a b) * (∑ a, ∑ b, V a b) * A (fun _ => ∑ a, W a) := by
  classical
  let o := Fintype.card (TrialNegativeSlots ε)
  let i := Fintype.card (TrialPositiveSlots ε)
  let split (m : ℕ) : Spins (m + 2) ≃ Component × (Component × Spins m) :=
    (Fin.consEquiv (fun _ : Fin (m + 2) => Component)).symm.trans
      ((Equiv.refl Component).prodCongr (Fin.consEquiv (fun _ : Fin (m + 1) => Component)).symm)
  let merge : Spins o × Spins i ≃ Spins n :=
    (Equiv.sumPiEquivProdPi (fun _ : Fin o ⊕ Fin i => Component)).symm.trans
      (Equiv.piCongrLeft (fun _ => Component) (trialSignedSlots ε))
  let rearrange : Spins (o + 2) × Spins (i + 2) ≃
      (Component × Component) × ((Component × Component) × Spins n) :=
    ((split o).prodCongr (split i)).trans <|
      (Equiv.prodProdProdComm _ _ _ _).trans <|
        (Equiv.refl _).prodCongr <|
          (Equiv.prodProdProdComm _ _ _ _).trans ((Equiv.refl _).prodCongr merge)
  have hTail (d : Spins (o + 2)) (e : Spins (i + 2)) :
      merge ((fun j => d j.succ.succ), (fun j => e j.succ.succ)) = trialSignedTail ε d e := by
    funext j
    obtain ⟨k, rfl⟩ := (trialSignedSlots ε).surjective j
    simp only [merge, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply, trialSignedTail,
      Equiv.symm_apply_apply]
    cases k <;> rfl
  have hRearrange (d : Spins (o + 2)) (e : Spins (i + 2)) :
      rearrange (d, e) = ((d 0, e 0), ((d 1, e 1), trialSignedTail ε d e)) := by
    change ((d 0, e 0), ((d 1, e 1), merge ((fun j => d j.succ.succ), (fun j => e j.succ.succ)))) = _
    rw [hTail]
  have hForm : (∑ v : Spins n, A (fun j => W (v j))) = A (fun _ => ∑ a, W a) :=
    (A.toMultilinearMap.map_sum (fun _ a => W a)).symm
  calc
    _ = ∑ z : Spins (o + 2) × Spins (i + 2),
        U (z.1 0) (z.2 0) * V (z.1 1) (z.2 1) * A (fun j => W (trialSignedTail ε z.1 z.2 j)) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ z : (Component × Component) × ((Component × Component) × Spins n),
        U z.1.1 z.1.2 * V z.2.1.1 z.2.1.2 * A (fun j => W (z.2.2 j)) := by
      apply Fintype.sum_equiv rearrange
      rintro ⟨d, e⟩
      rw [hRearrange]
    _ = (∑ a : Component × Component, U a.1 a.2) *
        (∑ b : Component × Component, V b.1 b.2) * (∑ v : Spins n, A (fun j => W (v j))) := by
      simp only [Fintype.sum_prod_type (α₁ := Component × Component), ← Finset.mul_sum,
        ← Finset.sum_mul]
    _ = _ := by rw [hForm, Fintype.sum_prod_type, Fintype.sum_prod_type]

end QG.Scalar.Fields
