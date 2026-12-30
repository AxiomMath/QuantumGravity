import QG.Scalar.Laboratory.Communication.Apertures.MonitorTests
import QG.Scalar.Laboratory.Communication.Apertures.MonitorFlights
import QG.Scalar.Laboratory.Communication.Controllers.ControllerCharge
import QG.Scalar.Laboratory.Communication.Offers.OfferMonitor

/-! One priced aperture chosen before the placement, on the complete
signed request. The retained physical monitor applies to the original stocks. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program Aperture pricedMesh perCut)

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m r j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}
  (K : UnitController E₀ install₀ F₀ P R η r)
  (e : ℕ ≃ Occupations (StageIndex (linkCount k)) m r)

/-- The same aperture, dimension and failure factor cover every
admissible placement. The per-cut allowance includes the register loss. -/
def UnitController.Monitored (w : Field x) (b : Budget k) (j : ℕ) : Prop :=
  ∀ E : Equipment w (physicalS j) (linkCount k),
    ∃ (d : ℕ) (Z : Aperture w j d),
      Z.R = b.radius ∧ d ≤ b.dimension ∧ pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width ∧
      Canonical.Timing.approximates Z E.modes
        (ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank) (tolerance k) ∧
      ∃ (H : Hilbert) (V : x.H.E →L[ℂ] H.E),
        (∀ v, ev v (apertureFailure Z) = ((‖V v‖ ^ 2 : ℝ) : ℂ)) ∧
        ∀ U : StockBand E.modes j (tolerance k),
          E.D = ScaledSpares.stageOrdinary E₀ E → U.B = QG.Scalar.Laboratory.LabTriangle.triangle →
          U.E = b.packet → U.d = carry (E₀.B.scaling (physicalS j)) K.d →
          ∀ (hj : 2 ≤ j) (hc : ‖U.d‖ ≤ physicalS j),
            (E.request U.labels hj U.E U.d U.symmetry.1 hc (K.scaledPulse e j)).Covers U.P →
            CoveredFrames U 1 (K.scaledPulse e j) E.ordinaryRows ∧
            ∀ s, FlightMonitor U (graphOrder k) E.ordinaryRows (K.scaledPulse e j s) V
              (perCut (linkCount k) b.steps (tolerance k) ^ 2 / 64)

/-- The position-dependent low itinerary is first tested on finitely many
modulations. Compactness and the state tail then give all programme rows
and dates with the original signed flight budget. -/
theorem UnitController.eventually_monitored (w : Field x) (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (b : Budget k) : ∃ (radius : ℝ) (bound : ℕ),
      ∀ᶠ j : ℕ in atTop, K.Monitored e w { b with radius := radius, dimension := bound } j := by
  let _ : Finite Preset := Fields.preset_finite
  have hτ : 0 < tolerance k := by unfold tolerance linkCount; positivity
  let B := perCut (linkCount k) b.steps (tolerance k) ^ 2 / 64
  have hB : 0 < B := by unfold B perCut; positivity
  have h₁ : 0 < B / 10 := by positivity
  obtain ⟨C,γ,hC,hZero,hγ,hFlights⟩ := exists_compact_flights b.packet K.conjugate.1
    (K.pulse e) (Equipment.ordinaryRows_compact (j := 0) E₀)
    (Equipment.ordinaryRows_norm (j := 0) E₀) h₁
  obtain ⟨I,α,hα,hTests⟩ := exists_packet_tests b.packet hC hZero hγ
  obtain ⟨_,_,hSupply⟩ := QG.Scalar.Laboratory.normalizedPacketSupply x
  have hξ : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ b.width :=
    b.eventually_ready.mono fun _ hj => hj.2.1
  obtain ⟨hConfined,_⟩ := hSupply (fun _ => b.width) (fun _ => b.pos) hξ
  obtain ⟨_,_,hFlight⟩ :=
    K.eventually_controller_flight e w hOrders b.packet (hConfined 0) (graphOrder k)
  obtain ⟨radius,bound,hPacket⟩ := K.eventually_packetTests (w := w) b I hτ hα
  refine ⟨radius,bound,?_⟩
  filter_upwards [hPacket, eventually_separatedBands x,
    eventually_physicalLift_cost h₁, hFlight 0] with j hA hBand hCost hFrames E
  obtain ⟨T,hT⟩ := exists_bandReader E₀.B (PresetScale.unit_fock E₀) hBand
  obtain ⟨d,Z,hRadius,hBound,hPrice,hApprox,hPoints⟩ := hA E
  obtain ⟨H,V,hNorm,hV⟩ := aperture_failure_factor Z
  have hSmall := hTests H (monitorMap E₀.B j T V) (monitorMap_bound hT hNorm) (by
    intro i hi
    change ‖V (x.J (T.adjoint (dilateFrame E₀.B j _)))‖ ≤ α
    rw [dilateFrame_packetMap]
    exact hPoints hT H V hV i hi)
  have hUnit := hFlights H (monitorMap E₀.B j T V) (monitorMap_bound hT hNorm) hSmall
  refine ⟨d,Z,hRadius,hBound,hPrice,hApprox,H,V,hV,?_⟩
  intro U hD hTri hE hd hj hc hCovered
  have hF : CoveredFrames U 1 (K.scaledPulse e j) E.ordinaryRows :=
    (hFrames E U hD hTri hE hd _ hj hc (K.scaledPulse_vec e j) hCovered).2.lower
      (by omega) (by omega)
  refine ⟨hF, fun s => ?_⟩
  exact flightMonitor_of_unit (PresetScale.unit_fock E₀) hT hNorm hTri hE hd
    (K.scaledPulse_vec e j s) (ScaledList.ordinaryRows_scale E₀ E hD) (hF s)
    hB (hCost (by unfold graphOrder; omega)) (hUnit s)

end QG.Scalar.Measurements.Laboratory
