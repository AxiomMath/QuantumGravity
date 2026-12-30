import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannel
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannelGeometry
noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel

open private removeSlot insertNth_perm channel_daughters_insert
  from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannelGeometry
open private channel_cross_cases from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkChannel
open private crossDaughters crossDaughters_incident mark_daughters_vec
  from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkCross

private theorem softMarkRoutes_output_hard {y : Shell 4} {H : ℝ}
    (h : ∀ i, H < ‖(![y 0,y 1,y 3] : Shell 3) i‖) {i : Fin 4} (hi : i ≠ 2) :
    H < ‖y i‖ := by
  fin_cases i
  · exact h 0
  · exact h 1
  · exact (hi rfl).elim
  · exact h 2

private theorem softMarkRoutes_append (q : Shell 2) (k : Space3) :
    Fin.append q (![k] : Shell 1) = Fin.insertNth (2 : Fin 3) k q := by
  funext j
  fin_cases j <;> rfl

/-- Either the join touches the soft leg or the soft label passes into slot 2. -/
theorem softMark_output_cases (ρ : Equiv.Perm (Fin 3)) (η : Equiv.Perm (Fin 4)) :
    (∀ (q : Shell 2) (k p : Space3) (L H : ℝ), L ≤ H → ‖k‖ ≤ L →
      let x := Fin.append q (![k] : Shell 1) ∘ ρ
      let y := fastTreeDaughters x p ∘ η
      (‖x 0‖ ≤ L → ‖p‖ ≤ H ∧ ‖x 0-p‖ ≤ H) →
      (∀ i, H < ‖(![y 0,y 1,y 3] : Shell 3) i‖) → False) ∨
    ∃ (τ : Equiv.Perm (Fin 2)) (κ : Equiv.Perm (Fin 3)),
      ∀ (q : Shell 2) (k p : Space3),
        let x := Fin.append q (![k] : Shell 1) ∘ ρ
        x 0 = (q ∘ τ) 0 ∧ fastTreeDaughters x p ∘ η =
          Fin.insertNth (2 : Fin 4) k (fastTreeDaughters (q ∘ τ) p ∘ κ) := by

  let b := ρ.symm 2
  have hρ : ρ b = 2 := ρ.apply_symm_apply 2
  have hinsert (q : Shell 2) (k : Space3) :
      Fin.append q (![k] : Shell 1) ∘ ρ = Fin.insertNth b k (q ∘ removeSlot ρ b 2) := by
    rw [softMarkRoutes_append]
    exact insertNth_perm ρ hρ k q
  by_cases hb : b = 0
  · left
    intro q k p L H hLH hk x y hsplit hhard
    have hx : x 0 = k := by
      change (Fin.append q (![k] : Shell 1) ∘ ρ) 0 = k
      rw [hinsert q k, hb, Fin.insertNth_apply_same]
    obtain ⟨hp, hrest⟩ := hsplit (by rwa [hx])
    have hFirst : ‖y (η.symm 0)‖ ≤ H := by
      change ‖fastTreeDaughters x p (η (η.symm 0))‖ ≤ H
      rw [Equiv.apply_symm_apply]
      exact hp
    have hSecond : ‖y (η.symm 1)‖ ≤ H := by
      change ‖fastTreeDaughters x p (η (η.symm 1))‖ ≤ H
      rw [Equiv.apply_symm_apply]
      exact hrest
    by_cases h : η.symm 0 = 2
    · have h' : η.symm 1 ≠ 2 := by
        rw [← h]
        exact η.symm.injective.ne (by decide)
      exact (softMarkRoutes_output_hard hhard h').not_ge hSecond
    · exact (softMarkRoutes_output_hard hhard h).not_ge hFirst
  · let a := η.symm b.succ
    have hη : η a = b.succ := η.apply_symm_apply _
    let τ := removeSlot ρ b 2
    let κ := removeSlot η a b.succ
    have hD (q : Shell 2) (k p : Space3) :
        fastTreeDaughters (Fin.append q (![k] : Shell 1) ∘ ρ) p ∘ η =
          Fin.insertNth a k (fastTreeDaughters (q ∘ τ) p ∘ κ) := by
      rw [hinsert q k, channel_daughters_insert _ _ _ hb]
      exact insertNth_perm η hη k _
    by_cases ha : a = 2
    · right
      refine ⟨τ, κ, fun q k p => ⟨?_, ?_⟩⟩
      · rw [hinsert q k, ← Fin.succAbove_ne_zero_zero hb, Fin.insertNth_apply_succAbove]
      · exact (hD q k p).trans (by rw [ha])
    · left
      intro q k p L H hLH hk x y _ hhard
      have hy : y a = k := by
        change (fastTreeDaughters (Fin.append q (![k] : Shell 1) ∘ ρ) p ∘ η) a = k
        rw [hD q k p, Fin.insertNth_apply_same]
      apply (softMarkRoutes_output_hard hhard ha).not_ge
      rw [hy]
      exact hk.trans hLH

/-- Unshifted incident pair on a crossed chart. -/
def SoftMarkCrossed (κ π : Equiv.Perm (Fin 3)) : Prop :=
  ∀ (q : Shell 2) (p : Space3),
    let v := (fastTreeDaughters q p ∘ κ) ∘ π
    fastTreeIncident v = softMarkInput true q p ∧
      ‖v 0‖ + ‖v 1‖ - ‖v 0 + v 1‖ = ‖p‖ + ‖q 1‖ - ‖p + q 1‖

private def softMarkRoutes_orientation (a : Bool) : Equiv.Perm (Fin 3) :=
  if a then (Equiv.swap 1 2).trans (Equiv.swap 0 2) else Equiv.swap 1 2

private theorem softMarkRoutes_orient (a : Bool) (q : Shell 2) (p : Space3) :
    fastTreeDaughters q p ∘ softMarkRoutes_orientation a = crossDaughters a q p := by
  rw [mark_daughters_vec]
  funext j
  cases a <;> fin_cases j <;> rfl

private theorem softMarkRoutes_cross (a : Bool) (q : Shell 2) (p : Space3) :
    ‖crossDaughters a q p 0‖ + ‖crossDaughters a q p 1‖ -
      ‖crossDaughters a q p 0 + crossDaughters a q p 1‖ =
        ‖p‖ + ‖q 1‖ - ‖p + q 1‖ := by
  cases a
  · rfl
  · change ‖q 1‖ + ‖p‖ - ‖q 1 + p‖ = _
    rw [add_comm (‖q 1‖) ‖p‖, add_comm (q 1) p]


theorem softMark_internal_cases (κ π : Equiv.Perm (Fin 3)) :
    (∀ (q : Shell 2) (p : Space3),
      fastTreeIncident ((fastTreeDaughters q p ∘ κ) ∘ π) = q) ∨
    ∃ (b : Bool) (τ : Equiv.Perm (Fin 3)), SoftMarkCrossed τ π ∧
      ∀ (q : Shell 2) (p : Space3),
        fastTreeDaughters q (if b then q 0-p else p) ∘ κ = fastTreeDaughters q p ∘ τ := by

  rcases channel_cross_cases (π.trans κ) with hret | ⟨orient, b, hcross⟩
  · exact Or.inl hret
  · let τ := π.symm.trans (softMarkRoutes_orientation orient)
    have hRoute (q : Shell 2) (p : Space3) :
        (fastTreeDaughters q p ∘ τ) ∘ π = crossDaughters orient q p := by
      rw [← softMarkRoutes_orient]
      funext j
      change fastTreeDaughters q p (softMarkRoutes_orientation orient (π.symm (π j))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    refine Or.inr ⟨b, τ, ?_, ?_⟩
    · intro q p
      dsimp only
      rw [hRoute q p]
      exact ⟨crossDaughters_incident orient q p, softMarkRoutes_cross orient q p⟩
    · intro q p
      funext j
      have h := congrFun (hcross q p) (π.symm j)
      change fastTreeDaughters q (if b then q 0-p else p) (κ (π (π.symm j))) =
        crossDaughters orient q p (π.symm j) at h
      rw [Equiv.apply_symm_apply, ← hRoute q p] at h
      exact h.trans (by simp only [Function.comp_apply, Equiv.apply_symm_apply])

end QG.Scalar.Scattering
