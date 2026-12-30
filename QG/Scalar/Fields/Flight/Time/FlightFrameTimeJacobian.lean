import QG.Scalar.Measurements.Stations.Variation.StationMomentumJacobian

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations
open NativePilotAdmission (pilotRadialADM)
open private matchedPolar_radial matchedRadialLinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private radialADMBilinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private vacuum_axis_norm from QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem flight_frame_time_jacobian
    {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b d t ε : ℝ} {χ : Test} {θ : Param} {P : SeedDiamondRawInputs e z τ b}
    {Q F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hf : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 → P.q (Q p) = F p)
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {p : QuotientPoint} (ht : t < p.1) (hd : p.1+p.2 < d) (hr : 0 < p.2)
    (hp : p ∈ stationOpticalSquare ε) :
    let a := Q p
    let T := fderiv ℝ P.q a (1,0)
    let R := fderiv ℝ P.q a (0,1)
    (T.1*R.2 - T.2*R.1) / P.fields.k a =
      -1 / (singletonLapse e z (F p) * singletonPsi e z (F p) ^ 2) := by
  intro a T R
  let ψ := singletonPsi e z (F p)
  let α := singletonLapse e z (F p)
  let β := singletonShift e z (F p)
  obtain ⟨hQ,ha,haPos,_,κ,_,_,_,hIn,_,_⟩ := h.interior p ht.le hd.le hr
  have hF := (h.changeRadius hχ hz hf ht hd hr).1
  have hPoint : P.q a = F p := hF.eq_of_nhds
  have hP : DifferentiableAt ℝ P.q a :=
    (P.smooth.contDiffAt ((P.open_u.prod P.open_s).mem_nhds ha)).differentiableAt (by norm_num)
  have hChain : fderiv ℝ F p = (fderiv ℝ P.q a).comp (fderiv ℝ Q p) := by
    rw [← hF.fderiv_eq, fderiv_comp p hP (hQ.differentiableAt (by norm_num))]
  have hRadial : fderiv ℝ F p (1,-1) = -κ • R := by
    rw [hChain, ContinuousLinearMap.comp_apply, hIn]
    change fderiv ℝ P.q a (0,-κ) = -κ • fderiv ℝ P.q a (0,1)
    rw [← map_smul]
    simp [Prod.smul_mk, smul_eq_mul]
  obtain ⟨_,hTime,_,hNull⟩ := A.jets p hp
  rw [hRadial] at hTime hNull
  change 0 < (-κ) * R.1 at hTime
  change (-κ) * R.2 = -(α / ψ^2 + β) * ((-κ) * R.1) at hNull
  have hκ : -κ ≠ 0 := (mul_ne_zero_iff.mp hTime.ne').1
  have hRay : R.2 = -(α / ψ^2 + β) * R.1 := by
    apply mul_left_cancel₀ hκ
    calc
      _ = -(α / ψ^2 + β) * ((-κ) * R.1) := hNull
      _ = _ := by ring
  obtain ⟨hψ,hα,_⟩ := A.pos (F p) (A.image p hp)
  change 0 < ψ at hψ
  change 0 < α at hα
  let n := QG.ScalarModel.axis (0 : Axis)
  have hn : ‖n‖ = 1 := vacuum_axis_norm 0
  obtain ⟨_,_,_,_,_,_,_,hMetric,_,_⟩ := seedRaw_regularFields (e := e) hχ hz P.regular
  have hRaw := (hMetric (F p) ⟨A.date (F p) (A.image p hp), mem_univ _⟩ (A.radius p hp hr) n hn).1
  have hRawAt : Canonical.waitMetric e [(z,0)] 0 (radialMap P.q a n) =
      pilotRadialADM ψ α β n := by
    rwa [radialMap, hPoint]
  have hFrame (w : QuotientPoint) : polarFrame P.q a n w 0 =
      ((fderiv ℝ P.q a w).1,(fderiv ℝ P.q a w).2 • n) := by
    rw [matchedPolar_radial hP]
    rfl
  have hBondi : metricPair (pilotRadialADM ψ α β n) (T.1,T.2 • n) (R.1,R.2 • n) =
      -P.fields.k a := by
    simpa [hRawAt, hFrame] using (P.fields.metric a ha haPos n hn).2 (1,0) (0,1) 0 0
  have hADM : metricPair (pilotRadialADM ψ α β n) (T.1,T.2 • n) (R.1,R.2 • n) =
      -α^2*T.1*R.1 + ψ^4*((T.2+β*T.1)*(R.2+β*R.1)) := by
    simpa using radialADMBilinear ψ α β (F p).2 hn T R 0 0
  have hDet : -α^2*T.1*R.1 + ψ^4*((T.2+β*T.1)*(R.2+β*R.1)) =
      α*ψ^2*(T.1*R.2 - T.2*R.1) := by
    rw [hRay]
    field_simp [hψ.ne']
    ring
  rw [hADM,hDet] at hBondi
  change (T.1*R.2 - T.2*R.1) / P.fields.k a = -1 / (α * ψ^2)
  apply (div_eq_div_iff (P.fields.k_pos a ha).ne' (mul_ne_zero hα.ne' (pow_ne_zero 2 hψ.ne'))).2
  linear_combination hBondi

end QG.Scalar.Fields
