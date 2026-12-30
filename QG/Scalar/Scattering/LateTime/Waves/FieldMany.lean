import QG.Scalar.Scattering.Products.FieldPhaseSplit

/-! The positive field partitions retained under conserving operations. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

/-- These partitions still have a genuine split and at least two distinct
groups. A row replacing active singletons can change the group count. -/
def FieldMany {k : ℕ} (π : SignedPhasePartition k) : Prop :=
  ∃ g, FieldBlocks g π ∧ 2 ≤ g ∧ g < k

theorem FieldMany.split {k : ℕ} {π : SignedPhasePartition k} (h : FieldMany π) :
    IsSplitPartition π := by
  obtain ⟨_,hp,_,hsp⟩ := h
  exact hp.split hsp

end QG.Scalar.Scattering
