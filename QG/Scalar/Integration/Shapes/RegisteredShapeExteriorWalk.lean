import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalWalk
import QG.Scalar.Integration.Shapes.RegisteredShapeRawMoving

/-! The independent stationary exterior and the one read at the
registered opening have literally the same walk data. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}

open QG.Scalar.Microscopic
open scoped Topology Matrix.Norms.L2Operator

variable (G : StationaryContactData d) (M : Allocation d)
    (Z : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
    (clearance : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ j > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G M F) j ^ n‖) atTop (𝓝 0))

local notation "T" => QG.Scalar.Microscopic.StationaryExterior.data G M Z E clearance decay

namespace OriginalWalk

def exterior : OriginalWalk x H F s where
  d := d
  initial := m
  gates := stationaryGatesWithExterior G M E
  walk := StationaryExterior.walk G M E decay
  orient := n
  frame := L
  partnerFrame := D
  ports := P
  axes := physicalHistoryAxes P
  transport := T
  turn := openingTurn
  shape := openingTurn_shape
  join := openingWaveCombine x H s

local notation "O" => exterior (m := m) (L := L) G M Z E clearance decay

theorem exterior_moving (X : Exit O) (z : Slot) (t : ℝ) (l : Option D.Index) (v : (T).K.E) :
    moving O X z t l v = rawMoving T X.Z z t l v := rfl

theorem ofOpening_stationary {w : Field x} {f : Factors x} {J : ℝ}
    {B : Canonical.BH.System w f J F} {copies : ℕ} (Q : PhysicalShapeDyads.Family B copies)
    (i : Fin copies) (k : Q.Late) (V : PhysicalStationaryOpening.Inputs B k.val.val) :
    ofOpening (PhysicalStationaryOpening.opening Q i k V) =
      exterior (m := Canonical.BH.IdleLaw.entry V.d B) (L := V.entrance.frames)
        V.contact V.allocation V.partnerDesign V.exterior V.partnerClearance V.decay := rfl

end OriginalWalk

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
