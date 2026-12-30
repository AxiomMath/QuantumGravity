import QG.Scalar.Laboratory.Communication.Offers.StageDesign
import QG.Scalar.Laboratory.Communication.Controllers.ScoredCalendar
import QG.Scalar.Laboratory.Communication.Controllers.MonitoredTable

/-! A monitored installation and full score bounds on one registered
calendar. The extra tests may depend on the entire unit design and mesh. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The stage designs precede the widths and calendars. Every allowed
placement uses the same aperture for the column tests and the two prices. -/
theorem exists_stageCalendar (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f)
    (extra : ∀ k, StageDesign w k → Budget k → ℕ → Prop)
    (hExtra : ∀ᶠ k in atTop, ∀ A : StageDesign w k, ∃ ξ > (0 : ℝ), ∀ b : Budget k,
      b.width ≤ ξ → ∀ᶠ j in atTop, extra k A b j) :
    ∃ (A : ∀ k, StageDesign w k) (b : ∀ k, Budget k) (D : Calendar),
      (∀ k, (A k).E.a = a ∧ (A k).E.B = S ∧ (A k).E.b = B) ∧
      ∀ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
        let k := D.stage j
        (b k).ready j ∧ ∃ (d : ℕ) (Z : Aperture w j d),
          pricedMesh Z (linkCount k) (graphOrder k) (b k).steps (b k).width ∧
          ((A k).K.Provides (A k).encoding w ha (b k) Z ∧ extra k (A k) (b k) j) ∧
          Scored Z C := by
  choose A hA using exists_stageDesign w a S B hx
  obtain ⟨l,C,_,hResidual⟩ := residual_chargeGraphs_of_priceSq hOrders S hF
  let test (k j : ℕ) (b : Budget k) (d : ℕ) (Z : Aperture w j d) :=
    (A k).K.Provides (A k).encoding w ha b Z ∧ extra k (A k) b j
  have hTest : ∀ᶠ k in atTop, ∃ b : Budget k, ∀ᶠ j : ℕ in atTop,
      ∃ (d : ℕ) (Z : Aperture w j d),
        pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width ∧ test k j b d Z := by
    filter_upwards [hExtra, eventually_ge_atTop l] with k hk hl
    obtain ⟨ξ,hξ,hTest⟩ := hk (A k)
    obtain ⟨ζ,hζ,hLate⟩ := (A k).K.eventually_ready (A k).H (A k).encoding
      (A k).hq (A k).hp (A k).use w hOrders ha (A k).small hResidual (by unfold graphOrder; omega)
    obtain ⟨b,hb⟩ := exists_budget_below k (lt_min hξ hζ)
    obtain ⟨radius,bound,hReady⟩ := hLate b (hb.trans (min_le_right _ _))
    let paid := { b with radius := radius, dimension := bound }
    refine ⟨paid, ?_⟩
    filter_upwards [hReady,hTest paid (hb.trans (min_le_left _ _))] with j hj hExtra'
    obtain ⟨d,Z,hMesh,hProvide⟩ := hj
    exact ⟨d,Z,hMesh,hProvide,hExtra'⟩
  obtain ⟨b,D,hD⟩ := exists_scored_calendar test hTest
  exact ⟨A,b,D,hA,hD⟩

end QG.Scalar.Measurements.Laboratory
