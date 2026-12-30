import QG.Scalar.Laboratory.Communication.Offers.CalibratedTable
import QG.Scalar.Laboratory.Communication.Offers.RunningMain
import QG.Scalar.Laboratory.Communication.Offers.TableDelivery
import QG.Scalar.Laboratory.Communication.Offers.TransferCalendar

/-! Delivery and the measured aperture prices of an announced stage. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition
open ScalarModel.Lab (Aperture Labels projection confined pricedMesh)
open StageTemplates (library)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {j k n d q steps : ℕ} {C δ : ℝ}

theorem RunningTable.delivery {E : Equipment w (physicalS j) n}
    {U : Canonical.Timing.StockBand E.modes j δ} {Z : Aperture w j d}
    (T : RunningTable E U q Z steps) (hBounds : RunBounds j n δ)
    (hC : StageLighting.control ≤ C) (hc : confined U.E C) (hZ : Scored Z C) :
    Canonical.Timing.Delivery library T.apparatus j n q C δ T.shots :=
  T.delivery_of_runs hBounds (T.runs_of_calibrated hBounds hC hc hZ.1 (T.calibrated hBounds hC))

/-- A controller, apparatus and priced aperture at one active index.
The compact flight lists and dial are fixed before choosing any projection. -/
structure PreparedStage (ha : Assigned x f) (A : StageDesign w k) (b : Budget k)
    (j : ℕ) (C : ℝ) where
  ready : b.ready j
  bounds : RunBounds j (linkCount k) (tolerance k)
  d : ℕ
  Z : Aperture w j d
  radius : Z.R = b.radius
  dimension : d ≤ b.dimension
  mesh : pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width
  scored : Scored Z C
  E : Equipment w (physicalS j) (linkCount k)
  shear : E.a = A.E.a
  sectors : E.B = A.E.B
  basis : E.b = A.E.b
  ordinary : E.D = ScaledSpares.stageOrdinary A.E E
  drive : ‖carry (A.E.B.scaling (physicalS j)) A.K.d‖ ≤ physicalS j
  tables : ∀ (labels : Labels x j) (cut : Op x.H) (support : projection labels cut)
    (fixed : ∀ v, QG.Scalar.Integration.registeredLateProduct f (cut v) = cut v)
    (fit : (A.K.request E b labels ready.1 drive A.encoding).PriorFit c x.F.energy
      (QG.Scalar.Integration.registeredPrincipalProduct f) cut),
    (A.K.request E b labels ready.1 drive A.encoding).Covers cut →
    Nonempty (RunningTable E (A.K.placedBand E b labels ready.1 drive A.encoding
      cut support ha fixed fit) (graphOrder k) Z b.steps)

theorem StageDesign.prepare (A : StageDesign w k) (b : Budget k) {ha : Assigned x f}
    (hb : RunBounds j (linkCount k) (tolerance k)) (hr : b.ready j)
    (Z : Aperture w j d) (hMesh : pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width)
    (hSupply : A.K.Provides A.encoding w ha b Z)
    (hTransfer : A.Transferable b j (transferCost (linkCount k))) (hScore : Scored Z C) :
    Nonempty (PreparedStage ha A b j C) := by
  obtain ⟨hR,hd,E,hj,hc,hs,hB,hb',hD,hTable⟩ := hSupply
  refine ⟨⟨hr,hb,d,Z,hR,hd,hMesh,hScore,E,hs,hB,hb',hD,hc,?_⟩⟩
  intro labels cut support fixed fit cover
  obtain ⟨T⟩ := hTable labels cut support fixed fit cover
  exact A.runningTable b hb hTransfer E hj hc labels cut support ha fixed fit T

end QG.Scalar.Measurements.Laboratory
