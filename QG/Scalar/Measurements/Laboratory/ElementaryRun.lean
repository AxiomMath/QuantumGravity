import QG.Scalar.Measurements.Laboratory.ElementaryPlan
import QG.Scalar.Measurements.Laboratory.ResidualTail

/-! A later physical registration uses the preselected stage at each
dyad. The scores and the installed controller use a single aperture. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan
open ScalarModel ScalarModel.Lab Boson
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
  (r : Registration c) (orders : QG.Scalar.Integration.RegisteredCutOrders r.x)
  (prices : ∀ᶠ k in atTop, r.priced (P k) (Q k))

include orders prices in
theorem prepared :
    ∃ N : ℕ, Y.start ≤ N ∧ ∀ j, N ≤ j →
      let k := Y.calendar.stage j
      Nonempty (PreparedStage r.assigned (r.design (Y.design k)) (Y.budget k) j Y.C) := by
  let D := Y.calendar
  let A (k : ℕ) := r.design (Y.design k)
  let test (k j : ℕ) (b : Budget k) (d : ℕ) (Z : Aperture r.field j d) :=
    (A k).K.Provides (A k).encoding r.field r.assigned b Z ∧
    (A k).Transferable b j (transferCost (linkCount k))
  obtain ⟨m, hResidual⟩ := eventual_residual_price orders completedSectors rfl
  have hReady : ∀ᶠ j in atTop, (Y.budget (D.stage j)).ready j ∧
      ∃ (d : ℕ) (Z : Aperture r.field j d),
        pricedMesh Z (linkCount (D.stage j)) (graphOrder (D.stage j))
          (Y.budget (D.stage j)).steps (Y.budget (D.stage j)).width ∧
        test (D.stage j) j (Y.budget (D.stage j)) d Z := by
    filter_upwards [eventually_ge_atTop Y.start, D.stage_top.eventually prices,
      D.stage_top.eventually hResidual] with j hj hPrice hCharge
    obtain ⟨hb, _, hEligible⟩ := Y.ready j hj
    obtain ⟨⟨d, Z, hMesh, hSupply⟩, hTransfer⟩ := hEligible r hPrice hCharge.1 hCharge.2
    exact ⟨hb, d, Z, hMesh, hSupply, hTransfer⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop Y.start).and
    (D.runBounds.and (D.scored Y.budget test hReady Y.C Y.positive)))
  refine ⟨N, (hN N le_rfl).1, fun j hj => ?_⟩
  obtain ⟨_, hRun, hb, _, Z, hMesh, ⟨hSupply, hTransfer⟩, hScore⟩ := hN j hj
  exact (A (D.stage j)).prepare _ hRun hb Z hMesh hSupply hTransfer hScore

/-- Extend the announcement to a chart with the specified prices.
The starting index may increase to pay for constants on this chart. -/
def stages : Announcement r.field r.assigned where
  design k := r.design (Y.design k)
  budget := Y.budget
  calendar := Y.calendar
  C := Y.C
  positive := Y.positive
  control := Y.control
  packets := Y.packets
  start := (Y.prepared r orders prices).choose
  stage j hj := Classical.choice ((Y.prepared r orders prices).choose_spec.2 j hj)

theorem starts : Y.start ≤ (Y.stages r orders prices).start :=
  (Y.prepared r orders prices).choose_spec.1

/-- Equality of the full kernel and compact lists, including all signed
dates and adjoint returns. -/
theorem registered_request {j : ℕ} (hj : (Y.stages r orders prices).start ≤ j) :
    ((Y.stages r orders prices).stage j hj).request (r.labels (ordinaryLabels (base c) j)) =
      Y.request j ((Y.starts r orders prices).trans hj) := by
  let D := (Y.stages r orders prices).stage j hj
  exact r.request (Y.design (Y.calendar.stage j)) (Y.budget (Y.calendar.stage j))
    D.ready.1 D.drive D.E D.ordinary

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
