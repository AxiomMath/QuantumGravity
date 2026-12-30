import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilJointEvent
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenMomentumPrecut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryPutMomentum
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLink

/-! The coefficient and focused-output momentum tests on the actual
stationary link source, from one whole frozen recoil comparison. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live places)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalRecoilEventCovariance

open PhysicalStationaryOpening (Family)
open OpeningInactiveStore (ReleasedRead)
open PhysicalStationaryLink (FeedInputs source)
open PhysicalPackedCoefficientSynthesis (jointContinuation)
open PhysicalStationaryInsertionMomentum (CoefficientMomentum places_momentum)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalStationaryPackedRead (readData)
open QG.Scalar.Integration (registeredStationaryCoefficient)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private momentumCut from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {C : IncidentCalibration.OnInputs a} {A : Family B}
  [∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
  [∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (inputs : ∀ key : Live B, FeedInputs (p := p) C A key)
  (key : Live B)

local notation "G" => source reads inputs key
local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

/-- The sole incidence premise is selection on the whole frozen recoil
field of the same source, for the same ordered pair of incident vectors.
All orientation, continuation, and radial transforms are the originals. -/
theorem source_coefficient_selection {U : Set Space3} (hU : MeasurableSet U)
    {v v' : x.H.E} (h : FourierSelection (G).recoil
      ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U)
      ((G).whole v) ((G).whole v')) (z : Slot) :
    CoefficientMomentum U (registeredStationaryCoefficient A key G z v)
      (registeredStationaryCoefficient A key G z v') := by
  let R (u : x.H.E) := jointContinuation (G) u z (fun e =>
    PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
      A.charts A.copy (late A.charts A.floor key) (A.atKey key) (G) u e z)
  apply stationaryCoefficient_selection A key (G)
    (fun u => (PhysicalOpeningContinuation.join_continuous x B.H key.val u).stronglyMeasurable)
    hU (R v) (R v')
  have hS := (measurable_const_smul (c.hbar / c.length)) hU
  unfold source at h ⊢
  exact preplacement_old_selection _ _ _ _ _ _ _ _ _ _ hS h

/-- The same exact whole-field comparison determines the physical
momentum action on two placements of the literal stationary source. -/
theorem source_places_selection {U : Set Space3} (hU : MeasurableSet U)
    {v v' y y' : x.H.E}
    (h : FourierSelection (G).recoil
      ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U)
      ((G).whole v) ((G).whole v'))
    (windows : Windows key.val (G).bodies.C) (gram : SameArmGram A key G)
    (hy : places (G) (readData A key (G) windows gram).read v y)
    (hy' : places (G) (readData A key (G) windows gram).read v' y') :
    momentumCut U y = y' :=
  places_momentum A key (G) (readData A key (G) windows gram) hU hy hy'
    (source_coefficient_selection reads inputs key hU h)

end QG.Scalar.Microscopic.PhysicalRecoilEventCovariance
