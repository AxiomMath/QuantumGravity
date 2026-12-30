import QG.Scalar.Measurements.Stations.Variation.StationMomentumRead
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJacobian
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScale
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeVector

/-! Original Cartesian jet representing the optical odd curl.
The three radial coefficients extend across the axis. -/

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

open Canonical.Null

def flightFrameTimeMetric (e : Canonical.Background x) (z w : Label) : Metric4 :=
  fun p => deriv (fun a : ℝ => metricPath c e.lift
    (e.flow (energyData c (z + a • w))) p) 0

def flightFrameTimeField (e : Canonical.Background x) (z w : Label)
    (y : QuotientPoint) : Axis → Function3 :=
  let ψ := singletonPsi e z
  let N := singletonLapse e z y
  flightFrameTimeVector (flightFrameTimeMetric e z w) y
    ((y.2 + 4*y.2^2 * fderiv ℝ ψ y (0,1) / ψ y) / N)
    ((4*y.2^2 * fderiv ℝ ψ y (1,0) / ψ y) / N) (y.2^2 / N)

def flightFrameTimeWeight (c : Constants) (m : ModeIndex) : ℝ :=
  Real.sqrt (angular m/(angular m-2)) / Real.sqrt (c.gamma*c.hbar) / angular m

/-- All dates and radii in the open cone, with both derivatives
of the conformal factor and the full shift in the null relation. -/
theorem flight_frame_time_read
    (h : StationOpticalWard e hχ θ z τ d t F u v W)
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (w : Label) (m : ModeIndex) (hm : m.type = .odd)
    {p : QuotientPoint} (ht : t < p.1) (hd : p.1+p.2 < d) (hr : 0 < p.2)
    (hp : p ∈ stationOpticalSquare ε) :
    W w m p = flightFrameTimeWeight c m *
      ∫ n : Angle, ∑ i : Axis, flightFrameTimeField e z w (F p) i n.val *
        oddCurl (modes.atMode m) n.val i ∂solid := by
  obtain ⟨P,hz,Q,hQ,hW⟩ := h
  let D := P.realize hχ hz
  let g := flightFrameTimeMetric e z w
  let a := Q p
  let y := F p
  let ψ := singletonPsi e z
  let N := singletonLapse e z y
  let T := stationMomentumScale ψ * stationMomentumTemporal modes m g
  let R := stationMomentumScale ψ * stationMomentumRadial modes m g
  have hCoord (q : QuotientPoint) (h₁ : t ≤ q.1) (h₂ : q.1+q.2 ≤ d) (h₃ : 0 < q.2) :
      P.q (Q q) = F q := (hW q h₁ h₂ h₃).1
  obtain ⟨_,ha,hPos,_⟩ := hQ.interior p ht.le hd.le hr
  have hPatch : a ∈ D.patch := ⟨ha.1,ha.2,hPos⟩
  have hPoint : P.q a = y := hCoord p ht.le hd.le hr
  have hIn := A.image p hp
  have hDate : y.1 ∈ Ioo (-τ) τ := A.date _ hIn
  have hψ : 0 < ψ y := (A.pos _ hIn).1
  have hN : 0 < N := (A.pos _ hIn).2.1
  have hRad : a.2 = ψ y ^ 2 * y.2 := by
    have hA := (P.stationOpticalRaw hχ hz).1 a ha hPos.le
    rw [hPoint] at hA
    exact hA.symm
  let J := (fderiv ℝ P.q a (1,0)).1 * (fderiv ℝ P.q a (0,1)).2 -
    (fderiv ℝ P.q a (1,0)).2 * (fderiv ℝ P.q a (0,1)).1
  have hDet : J / P.fields.k a = -1 / (N * ψ y ^ 2) :=
    flight_frame_time_jacobian hQ hχ hz hCoord A ht hd hr hp
  have hg (i j) : ContDiffOn ℝ 1 (fun q => g q i j) (Prod.fst ⁻¹' Ioo (-τ) τ) :=
    (stationMomentum_ward D E hLift hRadius w i j).of_le (by simp)
  obtain ⟨ht₀,hr₀,_⟩ := flight_frame_time_projection modes m hm g isOpen_Ioo hg hDate
  obtain ⟨hT,hR,hScale⟩ := flight_frame_time_scale (A.radius p hp hr)
    hψ (A.slope _ hIn).2.1 ht₀ hr₀ hN
  have hReg : ContDiffAt ℝ 2 P.q a :=
    (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)).of_le (by norm_num)
  have hPull := stationMomentum_pullback P.q hReg T R (by rw [hPoint]; exact hT)
    (by rw [hPoint]; exact hR) (stationProbeMixed D modes m g)
    (stationMomentum_form P hχ hz modes m hm g hg hPatch)
  let Z := Real.sqrt (angular m/(angular m-2)) / Real.sqrt (c.gamma*c.hbar)
  let U := y.2 + 4*y.2^2 * fderiv ℝ ψ y (0,1) / ψ y
  let V := 4*y.2^2 * fderiv ℝ ψ y (1,0) / ψ y
  let X := stationMomentumTemporal modes m g
  let Y := stationMomentumRadial modes m g
  calc
    W w m p = stationProbeCurl D modes m g a := (hW p ht.le hd.le hr).2 w m hm
    _ = Z * (a.2^3 * (J / P.fields.k a) *
        (fderiv ℝ T y (0,1) - fderiv ℝ R y (1,0))) := by
      unfold stationProbeCurl
      dsimp only
      rw [hPull,hPoint]
      change a.2^3 * _ / _ * (J * _) / P.fields.k a = _
      dsimp only [Z]
      ring
    _ = Z * ((U / N) * X y - (V / N) * Y y +
        (y.2^2 / N) * (fderiv ℝ Y y (1,0) - fderiv ℝ X y (0,1))) := by
      rw [hDet,hRad]
      apply congrArg (Z * ·)
      exact hScale.trans (by dsimp only [X,Y,U,V,N,ψ,y]; ring)
    _ = _ := by
      dsimp only [X,Y]
      rw [flight_frame_time_vector modes m hm g isOpen_Ioo hg hDate (U/N) (V/N) (y.2^2/N)]
      rw [← mul_div_assoc,← div_mul_eq_mul_div]
      rfl

end QG.Scalar.Fields
