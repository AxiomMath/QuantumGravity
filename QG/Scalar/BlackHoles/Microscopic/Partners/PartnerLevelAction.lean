import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts

/-! The full physical frame and its action at each finite charged level. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

open private action_on_levelFrame from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts
open private partnerLevelVacuum_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelFrame
open private partnerSlotColumn_orthogonal from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable {P : PartnerPorts.Data x H F d D} {m : ℕ} {κ : Type}

variable (Y : Walk x H g) (e : κ ↪ PartnerOutputIndex P m) (hs : 0 < spacing s)
variable (v₀ : Y.slot.rem.E) (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)

def partnerLevelColumn :
    PartnerLevelRows d D m ⊕ κ → Iso Y.slot.rem (partnerBodyHilbert x d D)
  | .inl i => partnerSlotColumn Y (partnerLevelVacuum i)
  | .inr i => (e i).column Y hs v₀ hv₀

theorem partnerLevelColumn_orthogonal (hnon : ∀ j, (e j).edge.word.val ≠ 0) :
    OrthogonalFamily ℂ (fun _ : PartnerLevelRows d D m ⊕ κ => Y.slot.rem.E)
      (partnerLevelColumn Y e hs v₀ hv₀) := by
  rintro (i | i) (j | j) h v u
  · exact partnerSlotColumn_orthogonal Y
      (fun h' => h (congrArg Sum.inl (partnerLevelVacuum_injective h'))) v u
  · exact ((e j).column_apply Y hs v₀ hv₀ u).symm ▸
      partnerLevelFrame_output_vacuum_inner Y e hs hnon v₀ hv₀ v u i j
  · rw [← inner_conj_symm]
    rw [show partnerLevelColumn Y e hs v₀ hv₀ (.inr i) v =
      PartnerWalk.output Y P (partnerBody x d D) m (e i).carried (e i).edge v from
      (e i).column_apply Y hs v₀ hv₀ v]
    rw [show partnerLevelColumn Y e hs v₀ hv₀ (.inl j) u =
      partnerSlotColumn Y (partnerLevelVacuum j) u from rfl]
    rw [partnerLevelFrame_output_vacuum_inner Y e hs hnon v₀ hv₀ u v j i, map_zero]
  · exact PartnerOutputIndex.columns_orthogonal Y hs v₀ hv₀
      (fun h' => h (congrArg Sum.inr (e.injective h'))) v u

private theorem levelColumn_apply (i : PartnerLevelRows d D m ⊕ κ) (v : Y.slot.rem.E) :
    Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v)
      (partnerLevelFrame e hs i) = partnerLevelColumn Y e hs v₀ hv₀ i v := by
  cases i with
  | inl i => exact partnerLevelFrame_vacuum Y e hs v i
  | inr i => exact (e i).coordinates_column Y hs v₀ hv₀ v

/-- The installed contact acts by its full finite matrix on incoming
and outgoing columns, with the identity on each Hilbert spectator. -/
theorem partnerLevelContact_action (hreal : ∀ a w, conj (P.angle a w) = P.angle a w)
    (L : ∀ m, PartnerLevelGate P g m) (m : ℕ)
    (i : PartnerLevelRows d D m ⊕ (L m).Out) (v : Y.slot.rem.E) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    let _ := (L m).finite
    partnerContactUnitary Y B.toBlocks.toMatrix (partnerLevelColumn Y (L m).output hs v₀ hv₀ i v) =
      ∑ j, (L m).gate j i • partnerLevelColumn Y (L m).output hs v₀ hv₀ j v := by
  dsimp only
  rw [← levelColumn_apply Y (L m).output hs v₀ hv₀ i v]
  simp_rw [← levelColumn_apply Y (L m).output hs v₀ hv₀ _ v]
  exact action_on_levelFrame Y hs v₀ hv₀ hreal L m i v

end QG.Scalar.Microscopic
