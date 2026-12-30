import QG.Scalar.Fields.Flight.Optics.FlightSpinFamily
import QG.Scalar.Fields.Flight.Optics.FlightOddClosure
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthImage

/-! The exact spherical pairing on every completed odd slot. The same
argument covers a programmed inverse and a separately chosen date. -/

noncomputable section

open Set Metric MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations Canonical.Null
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ δ C : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

/-- An equivariant operator on the incident amplitudes preserves the
absence of spin zero, with the actual energy-family inverse. -/
theorem flight_odd_pair (A : StationProbeBox B δ) (hτ : 0 < τ)
    (hs : δ ≤ stationSphericalCap e hτ) {θ : Param} (hθ : θ ∈ closedBall p B.r)
    (V : Inverse modes (B.D θ) true C) (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    {T : Amp → Amp} (hT : StationRotationMap T) {a : Amp} (ha : Amplitude a)
    (h : ∀ R : QG.Scalar.Binding.VacancyRotation, ∀ f, Amplitude f →
      pairAmp a (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp a f)
    {F : Profile} (hF : completed (B.D θ).B F) (ho : ∀ j, j.type ≠ .odd → F j = 0) :
    pairAmp a (T (V.f F)) = 0 := by
  refine flight_odd_closure V hT.1 ha ?_ hF ho
  intro j hj g hg ht
  have hu := (A.angular hτ hs hθ V hV hg ht j hj).map hT
  have hdeg : 0 < j.degree :=
    lt_of_lt_of_le (by norm_num : 0 < (2 : ℕ)) (j.high (by rw [hj]; decide))
  exact flight_spin_family ha h hdeg hu j.component

/-- The phase calibration needed by the physical marked frame uses
the undilated centre, even when the programmed and true axes differ. -/
theorem flight_odd_calibration (A : StationProbeBox B δ) (hτ : 0 < τ)
    (hs : δ ≤ stationSphericalCap e hτ) {θ : Param} (hθ : θ ∈ closedBall p B.r)
    (V : Inverse modes (B.D θ) true C) (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    {T : Amp → Amp} (hT : StationRotationMap T) {a : Amp} (ha : Amplitude a)
    (h : ∀ R : QG.Scalar.Binding.VacancyRotation, ∀ f, Amplitude f →
      pairAmp a (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp a f)
    {F : Profile} (hF : completed (B.D θ).B F) (ho : ∀ j, j.type ≠ .odd → F j = 0)
    {l : ℝ} (hl : 0 < l) :
    pairAmp (l • dilate l a) (dilate l (T (V.f F))) = 0 := by
  rw [← Complex.coe_smul,pair_smul_left,dilate_pair hl,
    flight_odd_pair A hτ hs hθ V hV hT ha h hF ho,mul_zero]

end QG.Scalar.Fields
