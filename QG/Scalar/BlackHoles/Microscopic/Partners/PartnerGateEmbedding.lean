import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelContacts
import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerReduction
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Replicate a finite stationary contact on the legal carried labels
and send every active address to its actual outgoing axis. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable (P : PartnerPorts.Data x H F d D) {m : ℕ}

private abbrev LegalLabel := {a : Option D.Index // PartnerWalk.legal s m a}

variable {κ : Type} (address : κ ↪ IdleLaw.Address)
variable (valid : ∀ j, acceptable d m (address j))

private def gateEdge (j : κ) : PartnerWalk.Edge d :=
  ⟨(address j).1, ⟨(address j).2.1, (valid j).2.1⟩,
    ⟨(address j).2.2, (valid j).2.2⟩⟩

private theorem gateEdge_address (j : κ) : (gateEdge address valid j).address = address j := rfl

variable (separated : ∀ j, PartnerWalk.crossing s m (address j).1 →
  PartnerWalk.disjointLines P (address j).2.2)

private def outgoingEmbedding : κ × LegalLabel (D := D) (m := m) ↪ PartnerOutputIndex P m where
  toFun j := ⟨gateEdge address valid j.1, j.2.val, j.2.property,
    Nat.le.intro (valid j.1).1, separated j.1⟩
  inj' := by
    intro a b h
    apply Prod.ext
    · apply address.injective
      exact congrArg (fun q : PartnerOutputIndex P m => q.edge.address) h
    · exact Subtype.ext (congrArg PartnerOutputIndex.carried h)

variable [Fintype κ] [DecidableEq κ]
variable (M : Matrix (Fin (dimension d m) ⊕ κ) (Fin (dimension d m) ⊕ κ) ℂ)
variable (hU : M ∈ Matrix.unitaryGroup (Fin (dimension d m) ⊕ κ) ℂ) (hS : Mᵀ = M)
variable (hnon : ∀ j, (address j).2.2 ≠ 0)
variable (hactive : ∀ j, ∃ k : Fin (dimension d m), g.C (address j) (m,k.val,0) ≠ 0)

private abbrev indexReorder :=
  Equiv.sumProdDistrib (Fin (dimension d m)) κ (LegalLabel (D := D) (m := m))

/-- Lift the actual finite symmetric gate with the identity on the
carried labels before inserting the outgoing packet. -/
def partnerGateOfAddress : PartnerLevelGate P g m where
  Out := κ × LegalLabel (D := D) (m := m)
  finite := inferInstance
  output := outgoingEmbedding P address valid separated
  nonempty := fun j => hnon j.1
  active := fun j => hactive j.1
  gate := Matrix.reindex indexReorder indexReorder (stationaryLabeledContact (LegalLabel (D := D) (m := m)) M)
  unitary := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (stationaryLabeledContact_unitary (Λ := LegalLabel (D := D) (m := m)) M hU hS).1
    rw [Matrix.star_eq_conjTranspose] at h
    let e := indexReorder (d := d) (D := D) (m := m) (κ := κ)
    have h' : Matrix.reindex e e (stationaryLabeledContact (LegalLabel (D := D) (m := m)) M) ∈
        Matrix.unitaryGroup (PartnerLevelRows d D m ⊕ (κ × LegalLabel (D := D) (m := m))) ℂ := by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
      change Matrix.reindexLinearEquiv ℂ ℂ e e _ * Matrix.reindexLinearEquiv ℂ ℂ e e _ = 1
      rw [Matrix.reindexLinearEquiv_mul, h]
      exact Matrix.reindexLinearEquiv_one ℂ ℂ e
    convert h' using 1
  symmetric := by
    rw [Matrix.transpose_reindex, (stationaryLabeledContact_unitary (Λ := LegalLabel (D := D) (m := m)) M hU hS).2]

theorem partnerGateOfAddress_output (j : κ × LegalLabel (D := D) (m := m)) :
    ((partnerGateOfAddress P address valid separated M hU hS hnon hactive).output j).edge.address =
      address j.1 := rfl

theorem partnerGateOfAddress_vacuum (i j : PartnerLevelRows d D m) :
    (partnerGateOfAddress P address valid separated M hU hS hnon hactive).gate (.inl i) (.inl j) =
      if i.2 = j.2 then M (.inl i.1) (.inl j.1) else 0 :=
  stationaryLabeledContact_read M _ _ i.2 j.2

theorem partnerGateOfAddress_nonempty (i : κ × LegalLabel (D := D) (m := m))
    (j : PartnerLevelRows d D m) :
    (partnerGateOfAddress P address valid separated M hU hS hnon hactive).gate (.inr i) (.inl j) =
      if i.2 = j.2 then M (.inr i.1) (.inl j.1) else 0 :=
  stationaryLabeledContact_read M _ _ i.2 j.2

end QG.Scalar.Microscopic
