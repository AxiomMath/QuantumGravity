import QG.Scalar.Laboratory.Communication.Controllers.ControllerMonitor

/-! A common monitored and charged installation on the preannounced request. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program Labels projection Aperture pricedMesh perCut)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m r j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}

/-- Every reading of this table uses the common installed modes, states,
aperture and per-cut price. -/
structure MonitoredTable (E : Equipment w (physicalS j) (linkCount k))
    (U : StockBand E.modes j (tolerance k))
    (K : UnitController E₀ install₀ F₀ P R η U.r)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m U.r)
    (b : Budget k) {d : ℕ} (aperture : Aperture w j d) extends OperatingTable E U K e where
  packet : U.E = b.packet
  mesh : pricedMesh aperture (linkCount k) (graphOrder k) b.steps U.E.ξ
  approx : Canonical.Timing.approximates aperture E.modes U.modes (tolerance k)
  charge : ∀ s, ProgrammeCharge U E.ordinaryRows (state s) (tolerance k / 4 * c.mass)
  frames : CoveredFrames U 1 (K.scaledPulse e j) E.ordinaryRows
  H : Hilbert
  V : x.H.E →L[ℂ] H.E
  factor : ∀ v, ev v (apertureFailure aperture) = ((‖V v‖ ^ 2 : ℝ) : ℂ)
  monitor : ∀ s, FlightMonitor U (graphOrder k) E.ordinaryRows (K.scaledPulse e j s) V
    (perCut (linkCount k) b.steps (tolerance k) ^ 2 / 64)

variable (K : UnitController E₀ install₀ F₀ P R η r)
  (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m r)

/-- Apparatus and aperture before placement. All placements on the announced
list obtain the same mesh, ordinary itinerary and discharge allowances. -/
def UnitController.Provides (w : Field x) {f : Factors x} (hA : Assigned x f)
    (b : Budget k) {j d : ℕ} (aperture : Aperture w j d) : Prop :=
  aperture.R = b.radius ∧ d ≤ b.dimension ∧
  ∃ (E : Equipment w (physicalS j) (linkCount k)) (hj : 2 ≤ j)
    (hc : ‖carry (E₀.B.scaling (physicalS j)) K.d‖ ≤ physicalS j),
    E.a = E₀.a ∧ E.B = E₀.B ∧ E.b = E₀.b ∧
    E.D = ScaledSpares.stageOrdinary E₀ E ∧
    ∀ (labels : Labels x j) (cut : Op x.H) (support : projection labels cut)
      (fixed : ∀ v, QG.Scalar.Integration.registeredLateProduct f (cut v) = cut v)
      (fit : (K.request E b labels hj hc e).PriorFit c x.F.energy (QG.Scalar.Integration.registeredPrincipalProduct f) cut),
      (K.request E b labels hj hc e).Covers cut →
      Nonempty (MonitoredTable E (K.placedBand E b labels hj hc e cut support hA fixed fit) K e b aperture)

def UnitController.Ready (w : Field x) {f : Factors x} (hA : Assigned x f)
    (b : Budget k) (j : ℕ) : Prop :=
  ∃ (d : ℕ) (aperture : Aperture w j d),
    pricedMesh aperture (linkCount k) (graphOrder k) b.steps b.width ∧ K.Provides e w hA b aperture

theorem UnitController.ready_of_monitored {f : Factors x} {hA : Assigned x f}
    {b : Budget k} (hPlace : K.Placeable e w hA b j) (hCharge : K.Charged e w b j)
    (hMonitor : K.Monitored e w b j) : K.Ready e w hA b j := by
  obtain ⟨E,hj,hc,ha,hB,hb,hD,hTable⟩ := hPlace
  obtain ⟨d,aperture,hRadius,hBound,hMesh,hApprox,H,V,hV,hControl⟩ := hMonitor E
  refine ⟨d,aperture,hMesh,hRadius,hBound,E,hj,hc,ha,hB,hb,hD,?_⟩
  intro labels cut support fixed fit hCover
  let U := K.placedBand E b labels hj hc e cut support hA fixed fit
  obtain ⟨T⟩ := hTable labels cut support fixed fit hCover
  obtain ⟨hFrames,hFlights⟩ := hControl U T.ordinary T.triangle rfl T.drive hj hc hCover
  exact ⟨⟨T, rfl, hMesh, hApprox, T.charges rfl hCharge, hFrames, H, V, hV, hFlights⟩⟩

theorem UnitController.eventually_ready (H : SparePlan x (linkCount k))
    {F₀ : Canonical.Spares.Frame E₀.D H.m}
    {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}
    (K : UnitController E₀ install₀ F₀ P R η r)
    (e : ℕ ≃ Occupations (StageIndex (linkCount k)) H.m r)
    (hFq : F₀.q = H.Q.q) (hFp : F₀.p = H.Q.p)
    (hUses : ∀ s, uses (P s).circle (StageParity.drive E₀.D 1))
    (w : Field x) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) {f : Factors x} (hA : Assigned x f)
    (hη : 2 * η ^ 2 < tolerance k ^ 2)
    {l : ℕ} {C : ℝ} (hResidual : ChargeResidualBound x l C) (hl : l ≤ graphOrder k) :
    ∃ ξ₀ > (0 : ℝ), ∀ b : Budget k, b.width ≤ ξ₀ →
      ∃ (radius : ℝ) (bound : ℕ), ∀ᶠ j : ℕ in atTop,
        K.Ready e w hA { b with radius := radius, dimension := bound } j := by
  obtain ⟨ξ₀,hξ,hLate⟩ :=
    K.eventually_charged H e hFq hFp hUses w hOrders hA hη hResidual hl
  refine ⟨ξ₀,hξ,fun b hb => ?_⟩
  obtain ⟨radius,bound,hFlight⟩ := K.eventually_monitored e w hOrders b
  refine ⟨radius,bound,?_⟩
  let paid := { b with radius := radius, dimension := bound }
  filter_upwards [hLate paid hb, hFlight] with j hPrice hMonitor
  exact K.ready_of_monitored e hPrice.1 hPrice.2 hMonitor

end QG.Scalar.Measurements.Laboratory
