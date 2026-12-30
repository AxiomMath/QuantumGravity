import QG.Scalar.Integration.ClockLines.RegisteredLineTransforms
import QG.Scalar.Integration.ClockLines.RegisteredLineIntervals
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineAge
import QG.Scalar.Integration.ClockLines.RegisteredLineReversal
import QG.Scalar.Integration.ClockCoordinates.RegisteredStoppedJoint

/-! The interval is read on the original clock coordinate. Reversal
reflects the entire event, including the upper age endpoint. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.MovingProduct (Cell)
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.OccupiedResidualSplit (residual)
open QG.Scalar.Binding.OccupiedEnlargement (travel)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open Canonical.ReleasedColumn (ReleaseIndex)
open private intervalEvent intervalEvent_measurable from QG.Scalar.Integration.ClockLines.RegisteredLineIntervals
open private blockMate_adjoint from QG.Scalar.Integration.Placement.RegisteredBlockHalves
open scoped SchwartzMap

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

set_option quotPrecheck false

variable (Z : RegisteredClockBlocks) {c : Constants} {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {j : ℕ} (D : LineData completedHilbert (Z.H j) μ)

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "joint" => μ.prod (volume : Measure (ℝ × ℝ × Space3))
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "mate" => (X).θ.boundary.symmetry.mate
local notation "adj" => (Z.put j).toContinuousLinearMap.adjoint

variable (hMate : ∀ u a,
    (elementaryInputs c).witness.θ.boundary.symmetry.mate (Z.put j ((Z.join j).pair u a)) =
      Z.put j ((Z.join j).pair ((elementaryInputs c).witness.θ.boundary.symmetry.mate u)
        (lineReflection Z.line a)))
    (f : completedHilbert.E → ReleaseIndex → completedHilbert.E)
    (hPair : ∀ u a, ∀ᵐ p : ReleaseIndex ∂(μ.prod (volume : Measure (ℝ × Space3))),
      D.coefficient ((Z.join j).pair u a) p = Z.line.Y a (clockSpeed Z.s j * p.2.1) • f u p)

local notation "rev" => Z.lineReverses c j hMate
local notation "tr" => D.transform X Z.s j (residual X)
    (Canonical.ReleasedColumn.TravelSplit.regroup (travel X j)) (Z.put j) (rev).place

include hPair in
private theorem positive_interval (v : (Z.H j).E) :
    ∀ᵐ p : ReleaseIndex ∂release, p.2.1 ∈ Set.Ioo (4 * r j * Z.s.h j) (r j ^ 4) →
      D.coefficient (Z.markedInterval ⟨j,true,false,0⟩ v) p = D.coefficient v p := by
  let a : Cell := ⟨j,true,false,0⟩
  filter_upwards [Z.lineCoefficient_position j μ D.coefficient f hPair _
    (intervalEvent_measurable Z a) v] with p hp ht
  exact hp.trans (ite_eq_left ⟨p.2.1, ht, by simp [a]⟩)

include hMate in
private theorem negative_interval (v : (Z.H j).E) :
    Z.blockMate c j (Z.markedInterval ⟨j,false,false,0⟩ v) =
      Z.markedInterval ⟨j,true,false,0⟩ (Z.blockMate c j v) := by
  let a : Cell := ⟨j,false,false,0⟩
  have hreflect : (fun t : ℝ => -t) ⁻¹' intervalEvent Z a = intervalEvent Z ⟨j,true,false,0⟩ := by
    ext t
    change -t ∈ (fun u : ℝ => (-1 : ℝ) * clockSpeed Z.s j * u) ''
      Set.Ioo (4 * r j * Z.s.h j) (r j ^ 4) ↔
      t ∈ (fun u : ℝ => (1 : ℝ) * clockSpeed Z.s j * u) ''
      Set.Ioo (4 * r j * Z.s.h j) (r j ^ 4)
    simp only [Set.mem_image, neg_mul, one_mul, neg_inj]
  have he := Z.blockMate_position c j hMate _ (intervalEvent_measurable Z a) v
  rw [hreflect] at he
  exact he

include hPair in
/-- Absorb the original marked projection on both signs of the actual stopped line. -/
theorem line_trim (side : Bool) (v : (Z.H j).E) :
    tr side (Z.markedInterval ⟨j,side,false,0⟩ v) = tr side v := by
  let R := residual X
  let G := (travel X j).regroup
  refine congrArg (D.fourier side) (lineFlightInput_project X μ Z j side D.coefficient
    (lineMate X (Z.put j)) (lineFibre X R G D.raw) D.norm_le
    (lineMate_norm X (Z.put j) (rev).place) (lineFibre_norm_le X R G D.raw D.contract)
    (lineFlightCoefficients_measurable X R G D.raw μ D.contract D.measurable (Z.H j)
      Z.s j side D.coefficient (lineMate X (Z.put j))) v ?_)
  cases side
  · change ∀ᵐ p : ReleaseIndex ∂release, _ →
      D.coefficient (Z.blockMate c j (Z.markedInterval ⟨j,false,false,0⟩ v)) p =
        D.coefficient (Z.blockMate c j v) p
    rw [Z.negative_interval hMate]
    exact Z.positive_interval D f hPair _
  · exact Z.positive_interval D f hPair v

/-- Pass conjugate reflection through the unplaced adjoint on every incident vector. -/
theorem line_opposite (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (hF : D.fourier = signedLineFourier X μ g hg b) (v : completedHilbert.E) :
    ∀ᵐ p : JointIndex ∂joint, Z.stoppedJoint D rev false v p =
      mate (Z.stoppedJoint D rev true (mate v) (p.1,p.2.1,p.2.2.1,-p.2.2.2)) := by
  change ∀ᵐ p : JointIndex ∂joint, tr false (adj v) p =
    mate (tr true (adj (mate v)) (p.1,p.2.1,p.2.2.1,-p.2.2.2))
  rw [← blockMate_adjoint Z rev v]
  exact D.transform_mate X Z.s j (residual X) (travel X j).regroup (Z.put j) (rev).place
    g hg b hF (adj v)

end QG.Scalar.Integration.RegisteredClockBlocks
