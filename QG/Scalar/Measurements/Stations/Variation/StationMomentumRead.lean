import QG.Scalar.Measurements.Stations.Variation.StationMomentumCurl
import QG.Scalar.Measurements.Stations.Variation.StationMomentumForm
import QG.Scalar.Measurements.Stations.Variation.StationMomentumPullback
import QG.Scalar.Measurements.Stations.Variation.StationMomentumJacobian
import QG.Scalar.Measurements.Stations.Variation.StationMomentumSplit
import QG.Scalar.Measurements.Stations.Variation.StationChangeScale
import QG.Scalar.Measurements.Stations.Optics.StationOpticalWaves

/-! The equatorial odd field is the angular projection of the lifted momentum. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b d ε : ℝ} {χ : Test} {hχ : Completion χ} {θ : Param}
  {F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
  {W : Label → ModeIndex → QuotientPoint → ℝ}

/-- The incoming chart's negative Jacobian cancels the sign of the ADM
curl. The mixed projection includes the longitudinal correction. -/
theorem StationOpticalWard.momentumRead
    (h : StationOpticalWard e hχ θ z τ d (-b) F u v W)
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hd : b < d) (hε : b < ε)
    (w : Label) (m : ModeIndex) (hm : m.type = .odd) :
    ∀ r ∈ Ioo 0 b, W w m (0,r) =
      (2*c.gamma / Real.sqrt (c.gamma*c.hbar)) * stationMomentumValue modes m
        (stationChangeScale e z) (stationMomentumRate E z w) r := by
  intro r hr
  obtain ⟨P,hz,Q,hQ,hW⟩ := h
  let D := P.realize hχ hz
  let g := (faceWardVariation D w).1
  let p : QuotientPoint := (0,r)
  let a := Q p
  let ψ := singletonPsi e z
  let N := singletonLapse e z p
  let T := stationMomentumScale ψ * stationMomentumTemporal modes m g
  let R := stationMomentumScale ψ * stationMomentumRadial modes m g
  have ht : -b < p.1 := neg_lt_zero.mpr (hr.1.trans hr.2)
  have hc : p.1+p.2 < d := by simpa [p] using hr.2.trans hd
  have hCoord (y : QuotientPoint) (hy : -b ≤ y.1) (hc' : y.1+y.2 ≤ d) (hx : 0 < y.2) :
      P.q (Q y) = F y := (hW y hy hc' hx).1
  obtain ⟨_,ha,hPos,_⟩ := hQ.interior p ht.le hc.le hr.1
  have hPatch : a ∈ D.patch := ⟨ha.1,ha.2,hPos⟩
  have hIn : r ∈ stationOpticalInterval ε := ⟨(neg_lt_zero.mpr A.width).trans hr.1,hr.2.trans hε⟩
  have hPoint : P.q a = p := (hCoord p ht.le hc.le hr.1).trans (A.equator r hIn)
  obtain ⟨hψ,hN,_⟩ := A.pos p (A.original p ⟨⟨neg_lt_zero.mpr A.width,A.width⟩,hIn⟩)
  change 0 < ψ p at hψ
  change 0 < N at hN
  have hRad : a.2 = ψ p ^ 2 * r := by
    have hA := (P.stationOpticalRaw hχ hz).1 a ha hPos.le
    rw [hPoint] at hA
    exact hA.symm
  let J := (fderiv ℝ P.q a (1,0)).1 * (fderiv ℝ P.q a (0,1)).2 -
    (fderiv ℝ P.q a (1,0)).2 * (fderiv ℝ P.q a (0,1)).1
  have hDet : J / P.fields.k a = -1 / (N * ψ p ^ 2) :=
    hQ.momentumJacobian hχ hz hCoord A ht (hr.2.trans hd) ⟨hr.1,hr.2.trans hε⟩
  obtain ⟨hT,hR,hCurl⟩ := stationMomentum_curl P hχ hz E hLift hRadius w modes m hm hr.1
  have hReg : ContDiffAt ℝ 2 P.q a :=
    (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)).of_le (by norm_num)
  have hPull := stationMomentum_pullback P.q hReg T R (by rw [hPoint]; exact hT)
    (by rw [hPoint]; exact hR) (stationProbeMixed D modes m g)
    (stationMomentum_form P hχ hz modes m hm g
      (fun i j => (stationMomentum_ward D E hLift hRadius w i j).of_le (by simp)) hPatch)
  let Y := stationChangeMixed modes m (stationMomentumRate E z w) r
  let Z := Real.sqrt (angular m/(angular m-2))
  let L := Real.sqrt (c.gamma*c.hbar)
  have hValue : fderiv ℝ T (P.q a) (0,1) - fderiv ℝ R (P.q a) (1,0) =
      -(2*N*c.gamma*ψ p^2) * Y / (r*ψ p^4) := by
    rw [hPoint]
    exact hCurl
  calc
    W w m (0,r) = stationProbeCurl D modes m g a := (hW p ht.le hc.le hr.1).2 w m hm
    _ = a.2^3 * Z / L * (J / P.fields.k a) * (-(2*N*c.gamma*ψ p^2) * Y / (r*ψ p^4)) := by
      unfold stationProbeCurl
      dsimp only
      rw [hPull,hValue]
      change a.2^3 * Z / L * (J * _) / P.fields.k a = _
      ring
    _ = _ := by
      rw [hDet,hRad]
      change _ = (2*c.gamma/L) * (r^2 * ψ p^2 * Z * Y)
      field_simp [hr.1.ne',hψ.ne',hN.ne']

end QG.Scalar.Measurements.Stations
