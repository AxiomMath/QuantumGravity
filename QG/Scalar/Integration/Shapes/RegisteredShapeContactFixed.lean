import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFrameAction

/-! The full installed contact is the identity on the orthogonal complement
of its original finite frame columns. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic
open private partnerContactUnitary_coordinate from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFrameAction
open private partnerSlotTotal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
open private slotAddress_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactBlocks

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (Y : Walk x H g) (B : PartnerContactFrames d D)

private theorem contact_column_pair (v : (partnerBodyHilbert x d D).E)
    (hv : ∀ p i u, ⟪B.frameColumn Y p i u, v⟫_ℂ = 0)
    (j : PartnerSlotIndex d D) (u : Y.slot.rem.E) :
    ⟪partnerContactUnitary Y B.toBlocks.toMatrix (partnerSlotColumn Y j u), v⟫_ℂ =
      ⟪partnerSlotColumn Y j u, v⟫_ℂ := by
  let p := (partnerSlotAddress j).price
  let := B.finite p
  let rows := partnerFrameRows (B.coordinates p)
  let E := partnerFrameMatrix (B.coordinates p)
  let U := partnerContactUnitary Y B.toBlocks.toMatrix
  have hrow (k : PartnerSlotIndex d D) (hk : k ∉ rows) :
      partnerSlotAddress k ∉ Set.range (B.toBlocks.label p) := by
    rintro ⟨l, hl⟩
    change partnerSlotAddress l.val = partnerSlotAddress k at hl
    exact hk (slotAddress_injective hl ▸ l.property)
  have hδ (k : PartnerSlotIndex d D) :
      lp.single (E := fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 j u k =
        (if k = j then (1 : ℂ) else 0) • u := by
    by_cases h : k = j
    · subst k
      rw [lp.single_apply_self]
      simp
    · rw [lp.single_apply_ne _ _ _ h, ite_eq_right h, zero_smul]
  by_cases hj : j ∈ rows
  · let b : rows := ⟨j, hj⟩
    let A : Matrix (B.Index p) rows ℂ := B.gate p * Eᴴ - Eᴴ
    have hem : embedPartnerBlock E (B.gate p) = 1 + E * A := by
      rw [embedPartnerBlock, Matrix.mul_sub, ← Matrix.mul_assoc]
      abel
    have hcol : U (partnerSlotColumn Y j u) =
        partnerSlotColumn Y j u + ∑ i : B.Index p, A i b • B.frameColumn Y p i u := by
      apply (partnerSlotCoordinates Y).injective
      apply lp.ext
      funext k
      change (partnerSlotCoordinates Y
        (partnerContactUnitary Y B.toBlocks.toMatrix (partnerSlotColumn Y j u))) k =
        (partnerSlotCoordinates Y (partnerSlotColumn Y j u +
          ∑ i : B.Index p, A i b • B.frameColumn Y p i u)) k
      have hFrame (i : B.Index p) :
          (partnerSlotCoordinates Y (B.frameColumn Y p i u)) k =
            ∑ l : rows, E l i •
              lp.single (E := fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 l.val u k := by
        change (partnerSlotCoordinates Y (Finsupp.linearCombination ℂ
          (fun a => partnerSlotColumn Y a u) (B.coordinates p i))) k = _
        rw [← partnerFrameMatrix_column Y (B.coordinates p) i u]
        simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
          Pi.smul_apply, E, rows]
        apply Finset.sum_congr rfl
        intro a _
        change E a i • (partnerSlotCoordinates Y (partnerSlotColumn Y a.val u)) k = _
        rw [partnerSlotCoordinates_column Y]
      rw [partnerContactUnitary_coordinate Y, map_add]
      simp only [lp.coeFn_add, Pi.add_apply, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
        lp.coeFn_smul, Pi.smul_apply, partnerSlotCoordinates_column Y j u, hδ k]
      simp_rw [hFrame]
      by_cases hk : k ∈ rows
      · let a : rows := ⟨k, hk⟩
        have hsum (i : B.Index p) :
            (∑ l : rows, E l i •
              lp.single (E := fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 l.val u k) =
              E a i • u := by
          rw [Finset.sum_eq_single a]
          · rw [lp.single_apply_self]
          · intro l _ hl
            rw [lp.single_apply_ne _ _ _ (fun he => hl (Subtype.ext he.symm)), smul_zero]
          · simp
        simp_rw [hsum]
        have he := B.toBlocks.entry_block (p := p) a b
        change B.toBlocks.entry (partnerSlotAddress k) (partnerSlotAddress j) =
          embedPartnerBlock E (B.gate p) a b at he
        change B.toBlocks.entry (partnerSlotAddress k) (partnerSlotAddress j) • u =
          _ + ∑ i, A i b • E a i • u
        rw [he, hem, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, add_smul,
          Finset.sum_smul]
        have hab : a = b ↔ k = j := Subtype.ext_iff
        simp_rw [hab, smul_smul, mul_comm (A _ _)]
      · have hne : k ≠ j := fun he => hk (he ▸ hj)
        have hz : B.toBlocks.entry (partnerSlotAddress k) (partnerSlotAddress j) = 0 := by
          by_cases hkp : (partnerSlotAddress k).price = p
          · rw [B.toBlocks.entry_at_price hkp (show (partnerSlotAddress j).price = p from rfl),
              extendContact_outside_left _ _ (hrow k hk),
              ite_eq_right (fun he => hne (slotAddress_injective he))]
          · exact ite_eq_right hkp
        have hsingle (l : rows) :
            lp.single (E := fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 l.val u k = 0 :=
          lp.single_apply_ne _ _ _ (fun he => hk (he ▸ l.property))
        change B.toBlocks.entry (partnerSlotAddress k) (partnerSlotAddress j) • u =
          (if k = j then (1 : ℂ) else 0) • u + _
        simp only [hz, ite_eq_right hne, hsingle, zero_smul, smul_zero, Finset.sum_const_zero, add_zero]
    change ⟪U (partnerSlotColumn Y j u), v⟫_ℂ = _
    rw [hcol, inner_add_left, sum_inner]
    simp only [inner_smul_left, hv, mul_zero, Finset.sum_const_zero, add_zero]
  · have hcol : U (partnerSlotColumn Y j u) = partnerSlotColumn Y j u := by
      apply (partnerSlotCoordinates Y).injective
      apply lp.ext
      funext k
      change (partnerSlotCoordinates Y
        (partnerContactUnitary Y B.toBlocks.toMatrix (partnerSlotColumn Y j u))) k =
        (partnerSlotCoordinates Y (partnerSlotColumn Y j u)) k
      rw [partnerContactUnitary_coordinate Y, partnerSlotCoordinates_column Y, hδ]
      change B.toBlocks.entry (partnerSlotAddress k) (partnerSlotAddress j) • u = _
      by_cases hkp : (partnerSlotAddress k).price = p
      · rw [B.toBlocks.entry_at_price hkp (show (partnerSlotAddress j).price = p from rfl),
          extendContact_outside_right _ _ (hrow j hj), slotAddress_injective.eq_iff]
        by_cases he : k = j <;> simp [he]
      · have hne : k ≠ j := fun hk => hkp (congrArg (fun l => (partnerSlotAddress l).price) hk)
        rw [ite_eq_right hne]
        exact congrArg (fun z : ℂ => z • u) (ite_eq_right hkp)
    change ⟪U (partnerSlotColumn Y j u), v⟫_ℂ = _
    rw [hcol]

/-- The installed contact fixes the complement of all its physical frame columns,
with the original spectator kept in each inner-product test. -/
theorem contact_fixed_of_frame_orthogonal (v : (partnerBodyHilbert x d D).E)
    (hv : ∀ p i u, ⟪B.frameColumn Y p i u, v⟫_ℂ = 0) :
    partnerContactUnitary Y B.toBlocks.toMatrix v = v := by
  let U := partnerContactUnitary Y B.toBlocks.toMatrix
  have h : U.symm v = v := by
    apply eqByTotal (partnerSlotTotal (D := D) Y)
    rintro ⟨j, u⟩
    rw [← U.inner_map_map, U.apply_symm_apply]
    exact contact_column_pair Y B v hv j u
  calc
    U v = U (U.symm v) := congrArg U h.symm
    _ = v := U.apply_symm_apply v

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
