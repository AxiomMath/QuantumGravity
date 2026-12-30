import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates
import QG.Scalar.Geometry.ForwardRates.ForwardLowerGraph

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical.BH.RegularFlow

def fourAuxiliaryIncrement (u : AuxiliarySlot → ScalarCompletion 4) : Aux :=
  ((dirichletValue 2 (u (false, none)), fun i => dirichletValue 2 (u (false, some i))),
    dirichletValue 2 (u (true, none)), fun i => dirichletValue 2 (u (true, some i)))

theorem fourAuxiliaryIncrement_slot (u : AuxiliarySlot → ScalarCompletion 4) (q : AuxiliarySlot) :
    auxiliarySlot (fourAuxiliaryIncrement u) q = ⇑(dirichletValue 2 (u q)) := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

/-- Independent completed free and auxiliary order-four increments. -/
abbrev StrongPhaseFourParameter := Phase × (AuxiliarySlot → ScalarCompletion 4)

/-- Only the auxiliary increments in the comparison are required to be Schwartz. -/
def PhaseFourSchwartzAuxiliary (z : StrongPhaseFourParameter) : Prop :=
  ∃ b : AuxiliarySlot → Test, ∀ q, z.2 q = includeScalar 4 (b q)

def phaseFourAuxiliary (a : Aux) (z : StrongPhaseFourParameter) : Aux :=
  a + fourAuxiliaryIncrement z.2

theorem phaseFourAuxiliary_slot (a : Aux) (z : StrongPhaseFourParameter) (q : AuxiliarySlot) :
    auxiliarySlot (phaseFourAuxiliary a z) q =
      auxiliarySlot a q + auxiliarySlot (fourAuxiliaryIncrement z.2) q := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem phaseFourAuxiliaryIncrement_test {z : StrongPhaseFourParameter}
    {b : AuxiliarySlot → Test} (h : ∀ q, z.2 q = includeScalar 4 (b q)) (q : AuxiliarySlot) :
    auxiliarySlot (fourAuxiliaryIncrement z.2) q = ⇑(b q) := by
  rw [fourAuxiliaryIncrement_slot, h q, dirichletValue_test]

private theorem phaseFourAuxiliaryIncrement_mem {z : StrongPhaseFourParameter}
    (hz : PhaseFourSchwartzAuxiliary z) (p : ℝ≥0∞) (q : AuxiliarySlot) :
    SpatialJetMemLp p (auxiliarySlot (fourAuxiliaryIncrement z.2) q) := by
  obtain ⟨b,hb⟩ := hz
  rw [phaseFourAuxiliaryIncrement_test hb]
  exact ⟨fun m => (b q).smooth m, fun l => by
    rw [spatialDifferentialWord_real, ← testDerivatives_apply]
    exact (testDerivatives l (b q)).memLp p volume⟩


/-- The completed auxiliary increment has a smooth physical representative. -/
def PhaseFourSmoothAuxiliary (z : StrongPhaseFourParameter) : Prop :=
  ∀ q : AuxiliarySlot, ∀ m : ℕ, ContDiff ℝ m (auxiliarySlot (fourAuxiliaryIncrement z.2) q)

theorem PhaseFourSchwartzAuxiliary.smooth {z : StrongPhaseFourParameter}
    (hz : PhaseFourSchwartzAuxiliary z) : PhaseFourSmoothAuxiliary z :=
  fun q m => (phaseFourAuxiliaryIncrement_mem hz ∞ q).smooth m


theorem phaseFourAuxiliary_eq_forward (a : Aux) (p : StrongPhaseFourParameter) :
    phaseFourAuxiliary a p = forwardAuxiliary 1 a p.2 := by
  rfl

end QG.Scalar.Geometry.Dirichlet
