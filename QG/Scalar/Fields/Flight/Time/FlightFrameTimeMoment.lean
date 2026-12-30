import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAverage
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePair
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeStrip

/-! A common Cartesian time average for the entire family
of odd angular tests on the optical strip. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b d ε t l : ℝ} {χ : Test} {hχ : Completion χ} {θ : Param}
  {F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
  {W : Label → ModeIndex → QuotientPoint → ℝ}

def flightFrameTimeMoment (e : Canonical.Background x) (z : Label)
    (F : QuotientPoint → QuotientPoint) (l : ℝ) (ψ : ℝ → ℝ) (n : ℤ)
    (w u₀ : Label) (r : ℝ) (i : Axis) (x : Space3) : ℂ :=
  ∫ s in (0:ℝ)..l, flightFrameTimeMix l ψ n (flightFrameTimeRay e z F w r)
    (flightFrameTimeRay e z F u₀ r) s i x

theorem flight_frame_time_moment
    (h : StationOpticalWard e hχ θ z τ (2*b) (-b) F u v W)
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (he : b < ε) (hl : l ∈ Ioo 0 b)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (n : ℤ) (w u₀ : Label)
    {r : ℝ} (hr : r ∈ Ioo 0 b) :
    let V := flightFrameTimeMoment e z F l ψ n w u₀ r
    (∀ i, ContDiff ℝ ∞ (V i)) ∧
    ∀ m : ModeIndex, m.type = .odd →
    (∫ t in (0:ℝ)..l, ((W w m (t,r) : ℂ) + Complex.I * (W u₀ m (t,r) : ℂ)) *
      (ψ t : ℂ) * (fourier n (t : AddCircle l) : ℂ)) =
    (flightFrameTimeWeight c m : ℂ) *
      ∫ a : Angle, ∑ i : Axis, V i a.val * (oddCurl (modes.atMode m) a.val i : ℂ) ∂solid := by
  intro V
  have hr' : r ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr A.width).trans hr.1, hr.2.trans he⟩
  have hs := flight_frame_time_strip h A E hLift hRadius hr'
  let R := fun y => flightFrameTimeRay e z F y r
  let v := flightFrameTimeMix l ψ n (R w) (R u₀)
  obtain ⟨hv,hV⟩ := flight_frame_time_average hl.1 (hl.2.trans he) hψ n
    (v := R w) (w := R u₀) (hs w) (hs u₀)
  refine ⟨hV,?_⟩
  intro m hm
  refine Eq.trans ?_ (congrArg ((flightFrameTimeWeight c m : ℂ) * ·)
    (flight_frame_time_fubini hl.1 (v := v) hv m))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hl.1.le] at ht
  have ht' : t ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr A.width).trans_le ht.1,ht.2.trans_lt (hl.2.trans he)⟩
  have hct (y : Label) (i : Axis) : Continuous (R y t i) := by
    have hc := (hs y i).continuousOn
    exact continuous_iff_continuousAt.mpr fun x =>
      ((hc.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t,x) ∈ Ioo (-ε) ε ×ˢ (univ : Set Space3) from ⟨ht',mem_univ x⟩)))).comp
        ((continuous_const.prodMk continuous_id).continuousAt)
  have ht₀ : -b < t := (neg_lt_zero.mpr (hl.1.trans hl.2)).trans_le ht.1
  have ht₁ : t+r < 2*b := by rw [two_mul]; exact add_lt_add (ht.2.trans_lt hl.2) hr.2
  have read (y : Label) := flight_frame_time_read h A E hLift hRadius y m hm
    (p := (t,r)) ht₀ ht₁ hr.1 ⟨ht',hr'⟩
  dsimp only
  rw [read w,read u₀]
  exact flight_frame_time_pair m (hct w) (hct u₀) (flightFrameTimeWeight c m)
    (ψ t : ℂ) (fourier n (t : AddCircle l))

end QG.Scalar.Fields
