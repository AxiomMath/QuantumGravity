import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalOrder
import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalExit
import QG.Scalar.Integration.Shapes.RegisteredShapeRawAngular
import QG.Scalar.Integration.Shapes.RegisteredShapeHighEntry

/-! The original finite entrance and decoder on the physical partner
ports. All data are taken at the stopped price, before the field. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic
open PhysicalOpeningFrames (frameHaar frameHaar_uniform frames)
open RegisteredClockBlocks (LineFlights)
open private rotMatrix from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

/-- Data of one selected contact and the ordered front on the original
mesh. The two visits, admission and dated projections are derived. -/
structure OriginalOpening {c : Constants} (x : Realized c) (H : Harmonics) (F : Barrier)
    {s : IdleLaw.Setting} (d : Mesh s) (m : ℕ) where
  contact : StationaryContactData d
  allocation : Allocation d
  exterior : ExteriorFallbackMargins d
  ports : PartnerPorts.Data x H F d (physicalPartnerFrame frameHaar_uniform H)
  design : StationaryPartnerDesign ports
  clearance : 3 * (ports.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s
  decay : ∀ j > 0, Tendsto (fun k : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates contact allocation F) j ^ k‖) atTop (𝓝 0)
  gap : PhysicalStationaryOpening.DatedExitBandGap d
  orient : ℕ
  rotate : Mat3 → Unitary (Dits orient) (Dits orient)
  action : ∀ g h, spinFrame g → spinFrame h → rotate (g * h) = (rotate h).trans (rotate g)
  spin : ∀ v w, ∃ p ∈ Driven.degree ⌊r s.1 ^ 2⌋₊,
    ∀ g, spinFrame g → p g = ⟪v, rotate g w⟫_ℂ
  enter : Iso (Dits orient) (Dits (dimension d m))
  order : OriginalOrder (frames s rotate action spin enter) ports

namespace OriginalOpening

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : IdleLaw.Setting} {d : Mesh s} {m : ℕ} (U : OriginalOpening x H F d m)
    {τ C : ℝ}

def exit (hlog : 1 ≤ Real.log s.2.1) :=
  OriginalWalk.dated (m := m) (L := frames s U.rotate U.action U.spin U.enter) U.contact
    U.allocation U.design U.exterior U.clearance U.decay U.gap hlog

/-- A single finite response for all input labels and all recoil centres. -/
def response (W : OriginalAxes x H QG.Scalar.Binding.radiusCalibration d (physicalPartnerFrame frameHaar_uniform H) τ C)
    (hlog : 1 ≤ Real.log s.2.1) : SlotResponse x.H frameHaar U.orient :=
  rawResponse U.order.admission
    (StationaryExterior.data U.contact U.allocation U.design U.exterior U.clearance U.decay)
    (U.exit hlog).Z (U.exit hlog).resolve.1 C W.axis W.partner.axis

end OriginalOpening

variable {c : Constants} {x : Realized c} {s₀ : Schedule} {s : IdleLaw.Setting}
    {d : Mesh s} {m : ℕ} {μ : Measure Front.Fine}

local notation "sgn" => x.θ.boundary.symmetry.sign

/-- The two finite ket tests and two key-local optical tests. The read
takes values in the original law of the line. -/
structure OpeningRead (P : LineFlights x s₀) (μ : Measure Front.Fine)
    (U : OriginalOpening x P.H P.F d m) where
  rows : (Dits U.orient).E →ₗᵢ[ℂ] Lp x.H.E 2 μ
  measurable : P.openingMeasurable s μ
  signKets : ∀ i, ∀ᵐ l ∂μ, rows (U.order.signedAction 1 (false,true) (ket i)) (Front.reverse l) =
    sgn (rows (ket i) l)
  rotateKets : ∀ R : Lorentz, ∀ hR : R.L (1,0) = (1,0), ∀ i, ∀ᵐ l ∂μ,
    rows (U.order.signedAction (rotMatrix (QG.Scalar.Binding.vacancyLorentzRotation R hR)) (false,false)
      (ket i)) l = x.F.boost R (rows (ket i) l)
  signRight : ∀ᵐ l ∂μ, key l.1 = s → ∀ z : x.H.E,
    P.openingRight s.1 (Front.reverse l) (sgn z) = sgn (P.openingRight s.1 l z)
  rotateRight : ∀ R : Lorentz, R.L (1,0) = (1,0) → ∀ᵐ l ∂μ, key l.1 = s → ∀ z : x.H.E,
    P.openingRight s.1 l (x.F.boost R z) = x.F.boost R (P.openingRight s.1 l z)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
