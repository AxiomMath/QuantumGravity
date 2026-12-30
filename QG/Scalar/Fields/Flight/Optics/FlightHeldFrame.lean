import QG.Scalar.Fields.Flight.Optics.FlightOddPair
import QG.Scalar.Measurements.Stations.Readout.StationHeldShift
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalReturn

/-! The calibrated matrix units at an actual marked date. -/

noncomputable section
open Set Metric
namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson QG.Scalar.Measurements.Stations
open Canonical.Null Canonical.Stations Canonical.MarkRead
open Barriers (modes)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- Any spherical calibration from the simultaneous flight estimate
gives the displaced physical matrix units at each held slot. -/
theorem flight_held_frame {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ δ C : ℝ} {p : Param}
    {B : SeedBox e hχ b τ p} (A : StationProbeBox B δ) (hτ : 0 < τ)
    (hs : δ ≤ stationSphericalCap e hτ) (htime : δ ≤ min e.small (e.time/τ))
    {S : History → Tangent} (hS : Canonical.Linearizes e S)
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (I : Band) (hI : I.B ≤ 7*b/8) {N : ℕ} {k : Scale N} {w : Field x}
    (U : Slots (B.prior hτ V I hI) k) (θ : (B.prior hτ V I hI).box)
    {t l : ℝ} (ht : |t| ≤ τ) (hl : 0 < l)
    (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis)
    (initial : Shift (fun i => (V θ.val θ.property).f (U.sample θ i false))
      (fun i => (V θ.val θ.property).f (U.sample θ i true)))
    {centre : Amp} (ha : Amplitude centre)
    (h : ∀ R : QG.Scalar.Binding.VacancyRotation, ∀ f, Amplitude f →
      pairAmp centre (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp centre f) :
    let P := B.prior hτ V I hI
    ∃ F : Frame w k l (fun i s => held S P θ l t (U.sample θ i s))
        (atMarkDisk (w := w) (S := S) (θ := θ) (L := l) t), F.centre = centre := by
  intro P
  have hT : StationRotationMap (S [(B.z θ.val,t)]).direct :=
    ⟨(S _).continuous.1,fun R _ hf =>
      (A.rotations hS hτ htime _ θ.property _ θ.property t ht R hf).1⟩
  refine writer_markFrame_exists_of_slots U θ t a sectors basis hx hl
    (station_held_shift U θ hl t initial) centre ha ?_
  intro i s
  have hShape := U.shape θ i s
  have he := flight_odd_calibration A hτ hs θ.property (V θ.val θ.property)
    (hV θ.val θ.property) hT ha h (F := U.sample θ i s) hShape.1.1 hShape.2 hl
  exact congrArg Complex.im he

end QG.Scalar.Fields
