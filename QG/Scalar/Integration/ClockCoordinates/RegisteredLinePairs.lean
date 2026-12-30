import QG.Scalar.Integration.ClockLines.RegisteredLinePhysical
import QG.Scalar.Integration.ClockLines.RegisteredPutPairs
import QG.Scalar.Integration.ClockLines.RegisteredPutMomentum

/-! Before placing the clock, test each pure source with its own
output on the left factor. The two added summands may transform
differently from the original band. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open QG.Scalar.Binding.OccupiedLineActions (rowGuard)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable (Z : RegisteredClockBlocks) {c : Constants} (j : ℕ) (μ : Measure Front.Fine)
    (P : LineFlights (elementaryInputs c).witness Z.s)
    (f : completedHilbert.E → ReleaseIndex → completedHilbert.E)

set_option quotPrecheck false

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "placed" => fun u a => Z.put j ((Z.join j).pair u a)
local notation "mateOp" => (X).θ.boundary.symmetry.mate
local notation "sgn" => (X).θ.boundary.symmetry.sign

/-- The same transported source z gives both the put identity and
the fibre test. Translations compare the physical premodulation
columns, on the actual guard. -/
structure LinePairs : Prop where
  reversal : ∀ u a, mateOp (placed u a) = placed (mateOp u) (lineReflection Z.line a)
  shift : ∀ Y u, ∃ z, (∀ a, translate X Y (placed u a) = placed z a) ∧
    ∀ᵐ p : ReleaseIndex ∂release, let q : ReleaseIndex := (p.1,p.2.1,p.2.2 - Y)
    rowGuard Z.s j p →
      (residual X).right.pull (P.before j p) (f z p) =
        (residual X).right.pull (P.before j q) (f u q)
  scalar : ∀ u, ∃ z, (∀ a, sgn (placed u a) = placed z a) ∧
    ∀ᵐ p : ReleaseIndex ∂release, f z p = sgn (f u (Front.reverse p.1,p.2))
  rotation : ∀ A : Lorentz, ∀ hA : A.L (1,0) = (1,0), ∀ u,
    ∃ z, (∀ a, (X).F.boost A (placed u a) = placed z a) ∧
    ∀ᵐ p : ReleaseIndex ∂release, f z p =
      (X).F.boost A (f u (p.1,p.2.1,(restLift A hA).momentum.symm p.2.2))

variable {Z j μ P f} (L : Z.LinePairs j μ P f)

include L in
/-- The negative preimage of the full clock cut equals the cut
itself. The marked interval used in the read is dealt with separately. -/
private theorem LinePairs.mateCut (v : (Z.H j).E) :
    mateOp (Z.put j (Z.cut j v)) = Z.put j (Z.cut j (Z.blockMate c j v)) := by
  let U : Set ℝ := {z | 3 * Δ Z.s j < |z|}
  have hU : MeasurableSet U := measurableSet_lt measurable_const continuous_abs.measurable
  have hneg : (fun t : ℝ => -t) ⁻¹' U = U := by ext t; simp [U]
  have h := Z.blockMate_position c j L.reversal U hU v
  rw [hneg] at h
  rw [← (Z.lineReverses c j L.reversal).place]
  exact congrArg (Z.put j) h

include L in
/-- Every Borel charge projection and the three other actions
preserve the original two-sided cut range. -/
theorem LinePairs.putActions (hj : Z.s.floor ≤ j) : Z.PutActions c j where
  momentum := Z.putMomentum_of_translate c j hj fun Y =>
    Z.mapsTo_cutRange_of_pairs j hj (translate X Y) fun u a => by
      obtain ⟨z, hz, _⟩ := L.shift Y u
      exact ⟨z, hz a⟩
  scalar := Z.mapsTo_cutRange_of_pairs j hj (unitaryOp sgn) fun u a => by
    obtain ⟨z, hz, _⟩ := L.scalar u
    exact ⟨z, hz a⟩
  mate := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Z.blockMate c j v, (L.mateCut v).symm⟩
  rotation A hA := Z.mapsTo_cutRange_of_pairs j hj (unitaryOp ((X).F.boost A)) fun u a => by
    obtain ⟨z, hz, _⟩ := L.rotation A hA u
    exact ⟨z, hz a⟩

end QG.Scalar.Integration.RegisteredClockBlocks
