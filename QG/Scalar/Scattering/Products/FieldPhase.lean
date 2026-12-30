import QG.Scalar.Scattering.Clustering.FieldSplit

/-! Number of positive spatial groups before free inversion.
Exactly one group is retained per incident label. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel

variable {n : ℕ}

def FieldBlocks (g : ℕ) (p : SignedPhasePartition n) : Prop :=
  IsSignedPhasePartition p ∧ (∀ a ∈ p, a.2 = false) ∧ p.card = g

theorem FieldBlocks.empty : FieldBlocks 0 (∅ : SignedPhasePartition 0) :=
  ⟨⟨by simp, fun i => Fin.elim0 i, by simp⟩, by simp, by simp⟩

/-- A phase expansion supported on the prescribed signed partitions. -/
def FieldPhaseOn (c : Constants) (P : SignedPhasePartition n → Prop) (u : ℝ → Sector n) : Prop :=
  ∃ f : SignedPhasePartition n → Sector n,
    (∀ p i, MemLp (fun k => f p k i) 2 volume) ∧
    (∀ p, ¬ P p → f p = 0) ∧
    ∀ t, u t =ᵐ[volume] signedPhaseSector c t f

def FieldPhase (c : Constants) (g : ℕ) (u : ℝ → Sector n) : Prop :=
  FieldPhaseOn c (FieldBlocks g) u

end QG.Scalar.Scattering
