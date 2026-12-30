import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates
import QG.Scalar.Geometry.ForwardRates.ForwardLowerGraph

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical.BH.RegularFlow

def threeAuxiliaryIncrement (u : AuxiliarySlot → ScalarCompletion 3) : Aux :=
  ((dirichletValue 1 (u (false, none)), fun i => dirichletValue 1 (u (false, some i))),
    dirichletValue 1 (u (true, none)), fun i => dirichletValue 1 (u (true, some i)))

theorem threeAuxiliaryIncrement_slot (u : AuxiliarySlot → ScalarCompletion 3) (q : AuxiliarySlot) :
    auxiliarySlot (threeAuxiliaryIncrement u) q = ⇑(dirichletValue 1 (u q)) := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

/-- Independent completed free and auxiliary order-three increments. -/
abbrev StrongPhaseThreeParameter := Phase × (AuxiliarySlot → ScalarCompletion 3)

/-- Only the auxiliary increments in the comparison are required to be Schwartz. -/
def PhaseThreeSchwartzAuxiliary (z : StrongPhaseThreeParameter) : Prop :=
  ∃ b : AuxiliarySlot → Test, ∀ q, z.2 q = includeScalar 3 (b q)

def phaseThreeAuxiliary (a : Aux) (z : StrongPhaseThreeParameter) : Aux :=
  a + threeAuxiliaryIncrement z.2

theorem phaseThreeAuxiliary_slot (a : Aux) (z : StrongPhaseThreeParameter) (q : AuxiliarySlot) :
    auxiliarySlot (phaseThreeAuxiliary a z) q =
      auxiliarySlot a q + auxiliarySlot (threeAuxiliaryIncrement z.2) q := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem phaseThreeAuxiliaryIncrement_test {z : StrongPhaseThreeParameter}
    {b : AuxiliarySlot → Test} (h : ∀ q, z.2 q = includeScalar 3 (b q)) (q : AuxiliarySlot) :
    auxiliarySlot (threeAuxiliaryIncrement z.2) q = ⇑(b q) := by
  rw [threeAuxiliaryIncrement_slot, h q, dirichletValue_test]

private theorem phaseThreeAuxiliaryIncrement_mem {z : StrongPhaseThreeParameter}
    (hz : PhaseThreeSchwartzAuxiliary z) (p : ℝ≥0∞) (q : AuxiliarySlot) :
    SpatialJetMemLp p (auxiliarySlot (threeAuxiliaryIncrement z.2) q) := by
  obtain ⟨b,hb⟩ := hz
  rw [phaseThreeAuxiliaryIncrement_test hb]
  exact ⟨fun m => (b q).smooth m, fun l => by
    rw [spatialDifferentialWord_real, ← testDerivatives_apply]
    exact (testDerivatives l (b q)).memLp p volume⟩


/-- The completed auxiliary increment has a smooth physical representative. -/
def PhaseThreeSmoothAuxiliary (z : StrongPhaseThreeParameter) : Prop :=
  ∀ q : AuxiliarySlot, ∀ m : ℕ, ContDiff ℝ m (auxiliarySlot (threeAuxiliaryIncrement z.2) q)

theorem PhaseThreeSchwartzAuxiliary.smooth {z : StrongPhaseThreeParameter}
    (hz : PhaseThreeSchwartzAuxiliary z) : PhaseThreeSmoothAuxiliary z :=
  fun q m => (phaseThreeAuxiliaryIncrement_mem hz ∞ q).smooth m


theorem phaseThreeAuxiliary_eq_forward (a : Aux) (p : StrongPhaseThreeParameter) :
    phaseThreeAuxiliary a p = forwardAuxiliary 0 a p.2 := by
  rfl

end QG.Scalar.Geometry.Dirichlet
