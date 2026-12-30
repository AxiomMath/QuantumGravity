import QG.Scalar.Integration.Shapes.RegisteredShapeExteriorActions
import QG.Scalar.Integration.Shapes.RegisteredShapeRawPlaceActions
import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalAxes
import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningLegs
import QG.Scalar.Integration.Shapes.RegisteredShapeRawBudget

/-! The original four signals carry the required rotations and sign
on the whole release law. Only the right optical action at the given
key enters the complementary leg. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

open QG.Scalar.Microscopic
open scoped Topology Matrix.Norms.L2Operator

variable (G : StationaryContactData d) (M : Allocation d)
    (Z : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
    (clearance : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ j > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G M F) j ^ n‖) atTop (𝓝 0))

local notation "T" => QG.Scalar.Microscopic.StationaryExterior.data G M Z E clearance decay

local notation "sgn" => x.θ.boundary.symmetry.sign

variable (X : OriginalWalk.Exit (OriginalWalk.exterior (m := m) (L := L) (d := d) (x := x)
    (H := H) (F := F) (D := D) (P := P) G M Z E clearance decay))

open private rotMatrix rotMatrix_proper inverseRotation rotFrame_preserving
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private recoilTurn recoilTurn_preserving jointTurn restore_sign restore_rotation
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions
open private rest_spatial from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedPlacedActions
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)

variable {b : Radius} {p : Body.Calibration b} {τ C : ℝ} (W : OriginalAxes x H p d D τ C)
    {s₀ : Schedule} (B : RegisteredClockBlocks.LineFlights x s₀)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : B.openingMeasurable s μ)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)
local notation "old" => B.openingComponent s h rows
local notation "signal" =>
  B.openingSignal s h rows (rawResponse A T X.Z X.resolve.1 C W.axis W.partner.axis)
local notation "joined" => rawJoined A T X.Z

local instance angularFrames : IsProbabilityMeasure L.μ := L.uniform.1

/-- Reversing the label flips exactly the second sign on the
continued field, after the common placement and centre restoration. -/
theorem openingSignal_exterior_sign (preserve : MeasurePreserving Front.reverse μ μ)
    (kets : ∀ i, ∀ᵐ l ∂μ, rows (A.rotate 1 (false,true) (ket i)) (Front.reverse l) =
      sgn (rows (ket i) l))
    (right : ∀ᵐ l ∂μ, key l.1 = s → ∀ z : x.H.E,
      B.openingRight s.1 (Front.reverse l) (sgn z) = sgn (B.openingRight s.1 l z))
    (u v : Lp x.H.E 2 release)
    (action : ∀ᵐ p ∂release, v p = sgn (u (Front.reverse p.1,p.2)))
    (z : Slot) (a : Signs) :
    ∀ᵐ q ∂ν, signal z a v q = sgn (signal z (a.1,!a.2) u q) := by
  have ho := B.openingLeg_sign s h rows (A.rotate 1 (false,true)) preserve kets right u v action
  have read := openingSignal_continued A T X.Z W.partner X.resolve.1 B h rows z
  filter_upwards [read a v, read (a.1,!a.2) u, Measure.quasiMeasurePreserving_fst.ae L.uniform.2.1,
    Measure.quasiMeasurePreserving_snd.ae ho] with q hv hu hg hl
  let f := fun j => old j u q.2
  let f' := fun j => old j v q.2
  have change := OriginalWalk.joined_sign A G M Z E clearance decay X q.1 hg a z q.2 f f' hl
  have placed := rawPlace_sum_sign W.partner W.low W.fixed z
    (fun l => joined q.1 a z l q.2.1 f') (fun l => joined q.1 (a.1,!a.2) z l q.2.1 f)
    change.1 change.2
  rw [hv, hu]
  exact (congrArg (restore x 0 q.2.2) placed).trans (restore_sign _ _)

/-- Rotate the physical field and pull the incident centre back by
the inverse rest rotation on the same stationary walk. -/
theorem openingSignal_exterior_rotation (R : Lorentz) (hR : R.L (1,0) = (1,0))
    (kets : ∀ i, ∀ᵐ l ∂μ,
      rows (A.rotate (rotMatrix (QG.Scalar.Binding.vacancyLorentzRotation R hR)) (false,false)
        (ket i)) l = x.F.boost R (rows (ket i) l))
    (right : ∀ᵐ l ∂μ, key l.1 = s → ∀ z : x.H.E,
      B.openingRight s.1 l (x.F.boost R z) = x.F.boost R (B.openingRight s.1 l z))
    (u v : Lp x.H.E 2 release)
    (action : ∀ᵐ p ∂release, v p = x.F.boost R (u (p.1,p.2.1,(restLift R hR).momentum.symm p.2.2)))
    (z : Slot) (a : Signs) :
    ∀ᵐ q ∂ν, signal z a v q = x.F.boost R (signal z a u
      (jointTurn (inverseRotation (QG.Scalar.Binding.vacancyLorentzRotation R hR)) q)) := by
  let r := QG.Scalar.Binding.vacancyLorentzRotation R hR
  let I := inverseRotation r
  have ho := B.openingLeg_rotation s h rows (A.rotate (rotMatrix r) (false,false)) R hR kets right u v action
  have read := openingSignal_continued A T X.Z W.partner X.resolve.1 B h rows z a
  have turn : MeasurePreserving (jointTurn I) ν ν :=
    (rotFrame_preserving I L.uniform).prod (recoilTurn_preserving I.val)
  filter_upwards [read v, turn.quasiMeasurePreserving.ae (read u),
    Measure.quasiMeasurePreserving_fst.ae L.uniform.2.1,
    Measure.quasiMeasurePreserving_snd.ae ho] with q hv hu hg hl
  let f := fun j => old j u (recoilTurn I.val q.2)
  let f' := fun j => old j v q.2
  have change := OriginalWalk.joined_rotation A G M Z E clearance decay X R hR q.1 hg a z q.2 f f' hl
  have placed := rawPlace_sum_rotation W.partner W.low R hR (rotMatrix r) (rotMatrix_proper r)
    (rest_spatial R hR) z (fun l => joined q.1 a z l q.2.1 f')
    (fun l => joined (rotMatrix I * q.1) a z l q.2.1 f) change.1 change.2
  rw [hv, hu]
  exact (congrArg (restore x 0 q.2.2) placed).trans (restore_rotation R hR _ _)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
