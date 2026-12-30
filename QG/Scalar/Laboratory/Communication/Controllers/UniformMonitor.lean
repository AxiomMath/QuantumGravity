import QG.Scalar.Laboratory.Communication.Controllers.ControllerMonitor
import QG.Scalar.Laboratory.Communication.Controllers.RetainRows
import QG.Scalar.Laboratory.Communication.Controllers.UniformAperture
import QG.Scalar.Laboratory.Communication.Controllers.UniformFlight
import QG.Scalar.Laboratory.Communication.Controllers.UniformOpening

/-! One aperture budget for the original pulse and row list at every
later registration supplying the specified waited graph bound. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Aperture pricedMesh perCut)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {c : Constants} {k : ℕ}

/-- The original unit pulse supplies the request and signed columns at
the actual registered aperture and covering projection. -/
def StageDesign.Monitored (A : StageDesign (baseField c) k) (r : Registration c)
    (b : Budget k) (j : ℕ) : Prop :=
  ∀ E : Equipment r.field (physicalS j) (linkCount k),
    ∃ (d : ℕ) (Z : Aperture r.field j d),
      Z.R = b.radius ∧ d ≤ b.dimension ∧ pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width ∧
      Canonical.Timing.approximates Z E.modes
        (ScaledBank.bank A.E.B (PresetScale.unit_fock (r.equipment A.E)) E.hS (r.bank A.K.bank))
        (tolerance k) ∧
      ∃ (H : Hilbert) (V : r.x.H.E →L[ℂ] H.E),
        (∀ v, ev v (apertureFailure Z) = ((‖V v‖ ^ 2 : ℝ) : ℂ)) ∧
        ∀ U : StockBand E.modes j (tolerance k),
          E.D = ScaledSpares.stageOrdinary (r.equipment A.E) E → U.B = QG.Scalar.Laboratory.LabTriangle.triangle →
          U.E = b.packet → U.d = carry (A.E.B.scaling (physicalS j)) A.K.d →
          ∀ (hj : 2 ≤ j) (hc : ‖U.d‖ ≤ physicalS j),
            (E.request U.labels hj U.E U.d U.symmetry.1 hc (A.K.scaledPulse A.encoding j)).Covers U.P →
            CoveredFrames U 1 (A.K.scaledPulse A.encoding j) E.ordinaryRows ∧
            ∀ s, FlightMonitor U (graphOrder k) E.ordinaryRows (A.K.scaledPulse A.encoding j s) V
              (perCut (linkCount k) b.steps (tolerance k) ^ 2 / 64)

/-- The elementary packet tests choose a common radius, dimension bound
and scale threshold for all allowed registrations. -/
theorem StageDesign.uniform_monitored (A : StageDesign (baseField c) k)
    (b : Budget k) (p : ℝ) (hp : 0 ≤ p) :
    ∃ (radius : ℝ) (bound : ℕ), ∀ᶠ j : ℕ in atTop, ∀ r : Registration c,
      WaitBound r.x A.E.B j (2 * graphOrder k) p →
      A.Monitored r { b with radius := radius, dimension := bound } j := by
  let _ : Finite Preset := Fields.preset_finite
  have hτ : 0 < tolerance k := by unfold tolerance linkCount; positivity
  let B := perCut (linkCount k) b.steps (tolerance k) ^ 2 / 64
  have hB : 0 < B := by unfold B perCut; positivity
  have h₁ : 0 < B / 10 := by positivity
  obtain ⟨C, γ, hC, hZero, hγ, hFlights⟩ := exists_compact_flights (x := base c)
    b.packet A.K.conjugate.1 (A.K.pulse A.encoding) (Equipment.ordinaryRows_compact (j := 0) A.E)
    (Equipment.ordinaryRows_norm (j := 0) A.E) h₁
  obtain ⟨I, α, hα, hTests⟩ := exists_packet_tests b.packet hC hZero hγ
  obtain ⟨_, _, hSupply⟩ := QG.Scalar.Laboratory.normalizedPacketSupply (base c)
  have hξ : ∀ᶠ j : ℕ in atTop, (j : ℝ)⁻¹ ≤ b.width :=
    b.eventually_ready.mono fun _ hj => hj.2.1
  obtain ⟨hConfined, _⟩ := hSupply (fun _ => b.width) (fun _ => b.pos) hξ
  have hFlight := uniform_scaledFrames (PresetScale.unit_fock A.E) A.K.conjugate
    (Equipment.ordinary_orders (j := 0) A.E) (A.K.pulse_orders A.encoding)
    b.packet (hConfined 0) (graphOrder k) 0 p hp
  obtain ⟨radius, bound, hPacket⟩ := A.uniform_packetTests b I hτ hα
  refine ⟨radius, bound, ?_⟩
  filter_upwards [hPacket, eventually_separatedBands (base c), eventually_physicalLift_cost h₁, hFlight]
    with j hA hBand hCost hFrames r hWait E
  have hFock := PresetScale.unit_fock (r.equipment A.E)
  obtain ⟨T, hT⟩ := exists_bandReader (x := r.x) A.E.B hFock hBand
  obtain ⟨d, Z, hRadius, hBound, hPrice, hApprox, hPoints⟩ := hA r E
  obtain ⟨H, V, hNorm, hV⟩ := aperture_failure_factor Z
  let M := monitorMap (x := r.x) A.E.B j T V
  have hMap := monitorMap_bound hT hNorm
  have hSmall := hTests H M hMap (by
    intro i hi
    change ‖V (r.x.J (T.adjoint (dilateFrame A.E.B j _)))‖ ≤ α
    rw [dilateFrame_packetMap (x := base c)]
    exact hPoints hT H V hV i hi)
  have hUnit := hFlights H M hMap hSmall
  refine ⟨d, Z, hRadius, hBound, hPrice, hApprox, H, V, hV, ?_⟩
  intro U hD hTri hE hd hj hc hCovered
  have hRows : carry (A.E.B.scaling (physicalS j)) '' (Equipment.ordinaryRows (j := 0) A.E) =
      E.ordinaryRows :=
    (congrArg (Set.image (carry (A.E.B.scaling (physicalS j)))) (r.rows A.E (r.equipment A.E) rfl rfl)).trans
      (ScaledList.ordinaryRows_scale (r.equipment A.E) E hD)
  have hFrame := (hFrames r hWait U hTri hE hd (hj := hj) (hc := hc) (hs := U.symmetry.1)
    (hW := E.ordinaryRows_compact) (A.K.scaledPulse_vec A.encoding j) hRows E.ordinaryRows_norm hCovered).2
  have hF : CoveredFrames U 1 (A.K.scaledPulse A.encoding j) E.ordinaryRows :=
    hFrame.lower (by omega) (by omega)
  refine ⟨hF, fun s => ?_⟩
  exact flightMonitor_of_unit hFock hT hNorm hTri hE hd (A.K.scaledPulse_vec A.encoding j s)
    hRows (hF s) hB (hCost (by unfold graphOrder; omega)) (hUnit s)

end QG.Scalar.Measurements.Laboratory
