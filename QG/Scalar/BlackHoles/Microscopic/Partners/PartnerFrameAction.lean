import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerFiniteFrame

/-! The actual charged contact acts on the installed finite frame with
the same stationary matrix and leaves the full spectator intact. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

open private partnerMatrixUnitary partnerMatrixUnitary_single from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
open private slotAddress_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactBlocks

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (Y : Walk x H g)

private theorem partnerContactUnitary_coordinate (M : PartnerContactMatrix d D)
    (k j : PartnerSlotIndex d D) (v : Y.slot.rem.E) :
    partnerSlotCoordinates Y (partnerContactUnitary Y M (partnerSlotColumn Y j v)) k =
      M.entry (partnerSlotAddress k) (partnerSlotAddress j) • v := by
  change partnerSlotCoordinates Y ((partnerSlotCoordinates Y).symm
    (partnerMatrixUnitary Y M (partnerSlotCoordinates Y (partnerSlotColumn Y j v)))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply, partnerSlotCoordinates_column, partnerMatrixUnitary_single]

namespace PartnerContactFrames

variable (B : PartnerContactFrames d D) (p : ℝ)

local instance : Fintype (B.Index p) := B.finite p

private theorem block_entry (k j : partnerFrameRows (B.coordinates p)) :
    B.toBlocks.entry (partnerSlotAddress k.val) (partnerSlotAddress j.val) =
      embedPartnerBlock (partnerFrameMatrix (B.coordinates p)) (B.gate p) k j :=
  B.toBlocks.entry_block (p := p) k j

private theorem entry_outside (k : PartnerSlotIndex d D) (j : partnerFrameRows (B.coordinates p))
    (hk : k ∉ partnerFrameRows (B.coordinates p)) :
    B.toBlocks.entry (partnerSlotAddress k) (partnerSlotAddress j.val) = 0 := by
  have hj : (partnerSlotAddress j.val).price = p := B.toBlocks.price p j
  by_cases h : (partnerSlotAddress k).price = p
  · rw [B.toBlocks.entry_at_price h hj, extendContact_outside_left]
    · refine ite_eq_right fun he => hk ?_
      rw [slotAddress_injective he]
      exact j.property
    · rintro ⟨l, hl⟩
      change partnerSlotAddress l.val = partnerSlotAddress k at hl
      exact hk (slotAddress_injective hl ▸ l.property)
  · unfold PartnerContactBlocks.entry
    exact ite_eq_right (fun he => h (he.trans hj))

/-- The installed frame column over the full original spectator. -/
abbrev frameColumn (i : B.Index p) (v : Y.slot.rem.E) : (partnerBodyHilbert x d D).E :=
  Finsupp.linearCombination ℂ (fun j => partnerSlotColumn Y j v) (B.coordinates p i)

theorem contact_frame_action (i : B.Index p) (v : Y.slot.rem.E) :
    partnerContactUnitary Y B.toBlocks.toMatrix (B.frameColumn Y p i v) =
      ∑ j, B.gate p j i • B.frameColumn Y p j v := by
  let E := partnerFrameMatrix (B.coordinates p)
  let M := embedPartnerBlock E (B.gate p)
  have hM := embedPartnerBlock_apply E (B.gate p) (B.gram p)
  apply (partnerSlotCoordinates Y).injective
  apply lp.ext
  funext k
  simp only [frameColumn]
  simp_rw [← partnerFrameMatrix_column Y (B.coordinates p)]
  simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  simp_rw [partnerContactUnitary_coordinate Y B.toBlocks.toMatrix,
    partnerSlotCoordinates_column Y]
  change (∑ j : partnerFrameRows (B.coordinates p),
      E j i • B.toBlocks.entry (partnerSlotAddress k) (partnerSlotAddress j.val) • v) =
    ∑ j, B.gate p j i • ∑ l : partnerFrameRows (B.coordinates p), E l j • lp.single (E := fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 l.val v k
  by_cases hk : k ∈ partnerFrameRows (B.coordinates p)
  · let a : partnerFrameRows (B.coordinates p) := ⟨k, hk⟩
    have hδ (j : B.Index p) : (∑ l : partnerFrameRows (B.coordinates p),
        E l j • lp.single (E := fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 l.val v k) = E a j • v := by
      rw [Finset.sum_eq_single a]
      · rw [lp.single_apply_self]
      · intro l _ hl
        have hne : k ≠ l.val := fun h => hl (Subtype.ext h.symm)
        rw [lp.single_apply_ne _ _ _ hne, smul_zero]
      · simp
    simp_rw [hδ]
    simp_rw [show ∀ j : partnerFrameRows (B.coordinates p),
      B.toBlocks.entry (partnerSlotAddress k) (partnerSlotAddress j.val) = M a j
      from fun j => B.block_entry p a j]
    simp_rw [smul_smul, mul_comm (E _ i), mul_comm (B.gate p _ i), ← Finset.sum_smul]
    exact congrArg (fun Q : Matrix (partnerFrameRows (B.coordinates p)) (B.Index p) ℂ =>
      Q a i • v) hM
  · have hδ (j : partnerFrameRows (B.coordinates p)) : lp.single (E := fun _ : PartnerSlotIndex d D => Y.slot.rem.E) 2 j.val v k = 0 :=
      lp.single_apply_ne _ _ _ fun h => hk (h ▸ j.property)
    simp only [B.entry_outside p k _ hk, hδ, zero_smul, smul_zero, Finset.sum_const_zero]

end PartnerContactFrames

end QG.Scalar.Microscopic
