import QG.Scalar.Integration.Shapes.RegisteredShapeRawMoving
import QG.Scalar.Integration.Charts.ChartRestriction

/-! The restricted walk and partner ports on the original elementary Fock carrier. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical QG.Witness QG.Boson QG.Approximation

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {ρ : ℝ} (hs : 0 < ρ) (hr : ρ ≤ (finalCut F p o).Q.cutoff.chart.radius)

local notation "X" => ChartRestriction.cut (finalCut F p o) hs hr
local notation "X₀" => (elementaryInputs c).witness

variable {H : Harmonics} {barrier : Barrier} {s : ScalarModel.BH.IdleLaw.Setting}
    {d : Mesh s} {gates : Gates barrier d}
    {μ : Measure Mat3} {D : PartnerFrame.Data s μ}

/-- Retype the original walk on the elementary witness. -/
def elementaryWalk (Y : Walk X H gates) : Walk X₀ H gates :=
  { Y with }

/-- Retype the original partner ports on the elementary witness. -/
def elementaryPorts (P : PartnerPorts.Data X H barrier d D) : PartnerPorts.Data X₀ H barrier d D :=
  { P with }

/-- Retype the original occupied walk, including both contacts and their strong exits. -/
def elementaryTransport {Y : Walk X H gates} {P : PartnerPorts.Data X H barrier d D}
    (T : PartnerWalk.Data Y P) :
    PartnerWalk.Data (elementaryWalk F p o hs hr Y) (elementaryPorts F p o hs hr P) :=
  { T with
    comparison := { T.comparison with }
    physical := { T.physical with } }

/-- The elementary moving read acts on the same vector with the same exit maps. -/
theorem rawMoving_elementary {Y : Walk X H gates} {P : PartnerPorts.Data X H barrier d D}
    (T : PartnerWalk.Data Y P) (exit : Option ℕ → Op completedHilbert)
    (z : ScalarModel.BH.IdleLaw.Slot) (t : ℝ) (l : Option D.Index) (v : T.K.E) :
    rawMoving (elementaryTransport F p o hs hr T) exit z t l v =
      rawMoving T exit z t l v := rfl

/-- The signed full field action is unchanged on the elementary witness. -/
theorem elementaryPorts_full (P : PartnerPorts.Data X H barrier d D)
    (g : Mat3) (e : PartnerFrame.Signs) :
    (QG.Scalar.Microscopic.physicalHistoryAxes (elementaryPorts F p o hs hr P)).full g e =
      (QG.Scalar.Microscopic.physicalHistoryAxes P).full g e := rfl

/-- The controlled ordinary action uses the same split on the elementary witness. -/
theorem elementaryPorts_rotate (P : PartnerPorts.Data X H barrier d D)
    (g : Mat3) (e : PartnerFrame.Signs) :
    (QG.Scalar.Microscopic.physicalHistoryAxes (elementaryPorts F p o hs hr P)).rotate g e =
      (QG.Scalar.Microscopic.physicalHistoryAxes P).rotate g e := rfl

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
