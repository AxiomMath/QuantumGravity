import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor
import QG.Scalar.Integration.Placement.RegisteredPhysicalEmission

/-! The original physical clock rotation on the common final registration. -/

noncomputable section

namespace QG.Scalar.Integration

open MeasureTheory ScalarModel Witness Boson QG.Approximation QG.Recognition
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalLevels)
open QG.Scalar.Microscopic.PhysicalClockFactor (Inputs image block blocks unitary cosine sine)

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    {S : PhysicalSources (elementaryInputs c).witness} {E : FactorInputs S}
    {f : Factors (elementaryInputs c).witness}
    (A : Inputs E f)
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (hOcc : F.occupied.map = f.occupied)

include hOcc in
private theorem registeredPhysicalClock_occupied :
    (registeredFactors F p o).occupied = f.occupied :=
  hOcc

/-- The full defect columns and their original spectral resolution remain
on the same Hilbert space. The occupied map identifies the inverse-image
exclusions and the fixed physical target on the final cut. -/
def registeredPhysicalClock :
    Inputs (registeredPhysicalEmission E F p o) (registeredFactors F p o) where
  defect := A.defect
  apart := A.apart
  secondApart := A.secondApart
  enclosed := A.enclosed
  targetHead := by
    rw [registeredPhysicalSources_levels S F p o true]
    exact A.targetHead
  occupiedTarget := by
    rw [registeredPhysicalSources_levels S F p o true,
      registeredPhysicalClock_occupied F p o hOcc]
    exact A.occupiedTarget
  originalSource := by
    rw [registeredPhysicalClock_occupied F p o hOcc]
    exact A.originalSource
  originalTarget := by
    rw [registeredPhysicalSources_levels S F p o true,
      registeredPhysicalClock_occupied F p o hOcc]
    exact A.originalTarget
  resolution := A.resolution
  angle := A.angle
  cosineBorel := A.cosineBorel
  sineBorel := A.sineBorel
  reduces := A.reduces

theorem registeredPhysicalClock_fields :
    let A' := registeredPhysicalClock A F p o hOcc
    A'.defect = A.defect ∧ A'.resolution = A.resolution ∧ A'.angle = A.angle :=
  ⟨rfl, rfl, rfl⟩

/-- The installed image is the same physical head applied to the same
completed second column. -/
theorem registeredPhysicalClock_image (j : ℕ) :
    image (registeredPhysicalClock A F p o hOcc) j = image A j := by
  apply ContinuousLinearMap.ext
  intro v
  let A' := registeredPhysicalClock A F p o hOcc
  have hHead : (image A' j v : completedHilbert.E) = E.head ((A.defect j).second v) :=
    QG.Scalar.Microscopic.PhysicalClockFactor.image_apply A' j v
  exact hHead.trans (QG.Scalar.Microscopic.PhysicalClockFactor.image_apply A j v).symm

private theorem clockRotationData_image_congr {H : Hilbert} {X : Type} [MeasurableSpace X]
    (σ : Spectral H X) (Q : Op H) (θ : X → ℝ) {J₁ J₂ : Op H}
    (hImage : J₁ = J₂) (hQ : IsStarProjection Q)
    (hInit₁ : J₁.adjoint * J₁ = Q) (hInit₂ : J₂.adjoint * J₂ = Q)
    (hApart₁ : Q * J₁ = 0) (hApart₂ : Q * J₂ = 0)
    (hCut : ∀ U, MeasurableSet U → Commute Q (σ.P U))
    (hCos : IsBoundedBorel (fun t => (Real.cos (θ t) : ℂ)))
    (hSin : IsBoundedBorel (fun t => (Real.sin (θ t) : ℂ))) :
    QG.Scalar.Microscopic.ClockRotationData.ofSpectral σ Q J₁ θ hQ hInit₁ hApart₁ hCut hCos hSin =
      QG.Scalar.Microscopic.ClockRotationData.ofSpectral σ Q J₂ θ hQ hInit₂ hApart₂ hCut hCos hSin := by
  subst J₂
  rfl

private theorem registeredPhysicalClock_block (j : ℕ) :
    block (registeredPhysicalClock A F p o hOcc) j = block A j := by
  let A' := registeredPhysicalClock A F p o hOcc
  exact clockRotationData_image_congr (A.resolution j) (A.defect j).source A.angle
    (registeredPhysicalClock_image A F p o hOcc j) (A.defect j).sourceProjection
    (block A' j).imageSource (block A j).imageSource
    (block A' j).imageApart (block A j).imageApart (A.reduces j) A.cosineBorel A.sineBorel

theorem registeredPhysicalClock_trig (j : ℕ) :
    let A' := registeredPhysicalClock A F p o hOcc
    cosine A' j = cosine A j ∧ sine A' j = sine A j := by
  have h := registeredPhysicalClock_block A F p o hOcc j
  exact ⟨congrArg QG.Scalar.Microscopic.ClockRotationData.cosine h, congrArg QG.Scalar.Microscopic.ClockRotationData.sine h⟩

private theorem clockBlocks_eq {H : Hilbert} {ι : Type} {D₁ D₂ : QG.Scalar.Microscopic.ClockBlocks H ι}
    (h : D₁.block = D₂.block) : D₁ = D₂ := by
  cases D₁
  cases D₂
  cases h
  rfl

/-- Equality of the full orthogonal-sum unitaries, including the common
perpendicular complement. -/
theorem registeredPhysicalClock_unitary :
    unitary (registeredPhysicalClock A F p o hOcc) = unitary A := by
  have h : blocks (registeredPhysicalClock A F p o hOcc) = blocks A :=
    clockBlocks_eq (funext (registeredPhysicalClock_block A F p o hOcc))
  exact congrArg QG.Scalar.Microscopic.ClockBlocks.unitary h

end QG.Scalar.Integration
