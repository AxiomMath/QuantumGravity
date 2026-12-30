import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRead
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSmooth

/-! The unprojected odd field extends jointly in signed optical
time and the Cartesian direction variable. -/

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

def flightFrameTimeRay (e : Canonical.Background x) (z : Label)
    (F : QuotientPoint → QuotientPoint) (w : Label) (r s : ℝ) : Axis → Function3 :=
  flightFrameTimeField e z w (F (s,r))

theorem flight_frame_time_strip
    (h : StationOpticalWard e hχ θ z τ (2*b) (-b) F u v W)
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {r : ℝ} (hr : r ∈ stationOpticalInterval ε) (w : Label) (i : Axis) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space3 => flightFrameTimeRay e z F w r p.1 i p.2)
      (Ioo (-ε) ε ×ˢ Set.univ) := by
  obtain ⟨P,hz,_⟩ := h
  let D := P.realize hχ hz
  let ψ := singletonPsi e z
  let N := singletonLapse e z
  let a := fun y : QuotientPoint =>
    (y.2 + 4*y.2^2 * fderiv ℝ ψ y (0,1) / ψ y) / N y
  let k := fun y : QuotientPoint =>
    (4*y.2^2 * fderiv ℝ ψ y (1,0) / ψ y) / N y
  let d := fun y : QuotientPoint => y.2^2 / N y
  obtain ⟨hψ,hN,_⟩ := seedRaw_regularFields (e := e) hχ hz P.regular
  intro p hp
  let y := F (p.1,r)
  have hq : (p.1,r) ∈ stationOpticalSquare ε := ⟨hp.1,hr⟩
  have hDate := A.date y (A.image _ hq)
  obtain ⟨h₁,h₂,_⟩ := A.pos y (A.image _ hq)
  have hg (x : Space3) (i j : Index) :
      ContDiffAt ℝ ∞ (fun q => flightFrameTimeMetric e z w q i j) (y.1,x) :=
    (stationMomentum_ward D E hLift hRadius w i j).contDiffAt
      ((isOpen_Ioo.preimage continuous_fst).mem_nhds hDate)
  have hO : IsOpen (Ioo (-τ) τ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hψ' : ContDiffAt ℝ ∞ ψ y := hψ.contDiffAt (hO.mem_nhds ⟨hDate,mem_univ _⟩)
  have hN' : ContDiffAt ℝ ∞ N y := hN.contDiffAt (hO.mem_nhds ⟨hDate,mem_univ _⟩)
  have hc (v : QuotientPoint) : ContDiffAt ℝ ∞
      (fun p : QuotientPoint => 4*p.2^2 * fderiv ℝ ψ p v / ψ p) y := by
    exact ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).mul
      ((hψ'.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).div hψ' h₁.ne'
  have ha : ContDiffAt ℝ ∞ a y := (contDiffAt_snd.add (hc (0,1))).div hN' h₂.ne'
  have hk : ContDiffAt ℝ ∞ k y := (hc (1,0)).div hN' h₂.ne'
  have hd : ContDiffAt ℝ ∞ d y := (contDiffAt_snd.pow 2).div hN' h₂.ne'
  have hF := A.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq)
  have hMap : ContDiffAt ℝ ∞ (fun p : ℝ × Space3 => (F (p.1,r),p.2)) p :=
    (hF.comp p (contDiffAt_fst.prodMk contDiffAt_const)).prodMk contDiffAt_snd
  exact ((flight_frame_time_smooth (p := y) (h := flightFrameTimeMetric e z w)
    hg ha hk hd i p.2).comp p hMap).contDiffWithinAt

end QG.Scalar.Fields
