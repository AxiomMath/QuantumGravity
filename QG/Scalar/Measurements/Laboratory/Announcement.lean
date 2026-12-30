import QG.Scalar.Laboratory.Communication.Offers.Delivery

/-! One selected pre-placement design on the elementary cut. Each
active index announces one list of columns for both signs and all guards. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson
open ScalarModel.Lab (Labels projection confined)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
  {ha : Assigned x f} {k j : ℕ} {A : StageDesign w k} {b : Budget k} {C : ℝ}

namespace PreparedStage

variable (D : PreparedStage ha A b j C)

def request (labels : Labels x j) : Request x.H j :=
  A.K.request D.E b labels D.ready.1 D.drive A.encoding

/-- The placement hypotheses concern the entire projection, with the
same late exclusion and graph comparison for all the requested rows. -/
structure Placement where
  labels : Labels x j
  cut : Op x.H
  support : projection labels cut
  fixed : ∀ v, QG.Scalar.Integration.registeredLateProduct f (cut v) = cut v
  fit : (D.request labels).PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) cut
  covers : (D.request labels).Covers cut

variable {D} (P : D.Placement)

def Placement.band : Canonical.Timing.StockBand D.E.modes j (tolerance k) :=
  A.K.placedBand D.E b P.labels D.ready.1 D.drive A.encoding P.cut P.support ha P.fixed P.fit

/-- Make the single choice before any date, alternative, input or test. -/
def Placement.table : RunningTable D.E P.band (graphOrder k) D.Z b.steps :=
  Classical.choice (D.tables P.labels P.cut P.support P.fixed P.fit P.covers)

theorem Placement.delivery (hC : StageLighting.control ≤ C) (hc : confined b.packet C) :
    Canonical.Timing.Delivery StageTemplates.library P.table.apparatus j (linkCount k)
      (graphOrder k) C (tolerance k) P.table.shots :=
  P.table.delivery D.bounds hC hc D.scored

end PreparedStage

/-- A single registered calendar and control constant. Only the finite
initial segment can lack an aperture. Each stage budget is fixed before
the dyad is queried. -/
structure Announcement (w : Field x) {f : Factors x} (ha : Assigned x f) where
  design : ∀ k, StageDesign w k
  budget : ∀ k, Budget k
  calendar : Calendar
  C : ℝ
  positive : 0 < C
  control : StageLighting.control ≤ C
  packets : ∀ k, confined (budget k).packet C
  start : ℕ
  stage : ∀ j, start ≤ j →
    PreparedStage ha (design (calendar.stage j)) (budget (calendar.stage j)) j C

theorem exists_announcement (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f) :
    ∃ L : Announcement w ha, ∀ k,
      (L.design k).E.a = a ∧ (L.design k).E.B = S ∧ (L.design k).E.b = B := by
  obtain ⟨A,b,D,C,hA,hC,hControl,hConfined,hT⟩ := exists_transferCalendar w a S B hx hF orders ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hT
  have hStage (j : ℕ) (hj : N ≤ j) :
      Nonempty (PreparedStage ha (A (D.stage j)) (b (D.stage j)) j C) := by
    obtain ⟨hBounds,hReady,_,Z,hMesh,⟨hSupply,hTransfer⟩,hScore⟩ := hN j hj
    exact (A (D.stage j)).prepare _ hBounds hReady Z hMesh hSupply hTransfer hScore
  exact ⟨⟨A,b,D,C,hC,hControl,hConfined,N,fun j hj => Classical.choice (hStage j hj)⟩,hA⟩

/-- The placement and both comparisons below refer to this very choice. -/
def announceStages (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f) : Announcement w ha :=
  (exists_announcement w a S B hx hF orders ha).choose

theorem announceStages_coordinates (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f) :
    let L := announceStages w a S B hx hF orders ha
    ∀ k, (L.design k).E.a = a ∧ (L.design k).E.B = S ∧ (L.design k).E.b = B :=
  (exists_announcement w a S B hx hF orders ha).choose_spec

end QG.Scalar.Measurements.Laboratory
