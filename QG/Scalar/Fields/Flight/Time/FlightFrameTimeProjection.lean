import QG.Scalar.Measurements.Stations.Variation.StationMomentumProjection

/-! Differentiation of the temporal and radial odd projections on an open time strip. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations
open private flatFaceSolid_hasFDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimSolidDerivative
open private oddEnergy_integrand oddEnergy_integrand_smooth oddEnergy_projection
  oddEnergy_projection_fderiv oddEnergy_partial from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

set_option autoImplicit false

theorem flight_frame_time_projection (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd)
    (h : Metric4) {O : Set ℝ} (hO : IsOpen O)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun z => h z i j) (Prod.fst ⁻¹' O))
    {p : QuotientPoint} (ht : p.1 ∈ O) :
    DifferentiableAt ℝ (stationMomentumTemporal H m h) p ∧
    DifferentiableAt ℝ (stationMomentumRadial H m h) p ∧
    fderiv ℝ (stationMomentumTemporal H m h) p (0,1) =
      (∫ n : Angle, ∑ j : Axis,
        fderiv ℝ (fun z => h z 0 j.succ) (p.1,p.2 • n.val) (0,n.val) *
          oddCurl (H.atMode m) n.val j ∂solid) / angular m ∧
    fderiv ℝ (stationMomentumRadial H m h) p (1,0) =
      (∫ n : Angle, ∑ j : Axis, (∑ i : Axis,
        fderiv ℝ (fun z => h z i.succ j.succ) (p.1,p.2 • n.val) (1,0) * n.val i) *
          oddCurl (H.atMode m) n.val j ∂solid) / angular m := by
  let y (q : FlatFaceRayPoint) : Four := (q.1.1,q.1.2 • q.2)
  let T (q : FlatFaceRayPoint) (j : Axis) := h (y q) 0 j.succ
  let R (q : FlatFaceRayPoint) (j : Axis) := ∑ i : Axis, h (y q) i.succ j.succ * q.2 i
  have hy : ContDiff ℝ 1 y :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.smul contDiff_snd)
  have hEntry (n : Angle) (i j : Index) :
      ContDiffAt ℝ 1 (fun z => h z i j) (p.1,p.2 • n.val) :=
    (hs i j).contDiffAt ((hO.preimage continuous_fst).mem_nhds ht)
  have hPull (n : Angle) (i j : Index) :
      ContDiffAt ℝ 1 (fun q => h (y q) i j) (p,n.val) := by
    have hAt : ContDiffAt ℝ 1 (fun z => h z i j) (y (p,n.val)) := hEntry n i j
    exact hAt.comp (p,n.val) hy.contDiffAt
  have hT (n : Angle) (j : Axis) : ContDiffAt ℝ 1 (fun q => T q j) (p,n.val) :=
    hPull n 0 j.succ
  have hR (n : Angle) (j : Axis) : ContDiffAt ℝ 1 (fun q => R q j) (p,n.val) :=
    ContDiffAt.sum fun i _ => (hPull n i.succ j.succ).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (p,n.val) contDiffAt_snd)
  have hDiff {A : FlatFaceRayPoint → Axis → ℝ}
      (hA : ∀ n : Angle, ∀ j, ContDiffAt ℝ 1 (fun q => A q j) (p,n.val)) :
      DifferentiableAt ℝ (oddEnergy_projection H m A) p :=
    (flatFaceSolid_hasFDerivAt fun n => oddEnergy_integrand_smooth H hm n (hA n)).differentiableAt
  have hDT (n : Angle) (j : Axis) :
      oddEnergy_partial T (0,1) (p,n.val) j =
        fderiv ℝ (fun z => h z 0 j.succ) (p.1,p.2 • n.val) (0,n.val) := by
    have hLine : HasDerivAt (fun ρ : ℝ => (p.1,ρ • n.val)) (0,n.val) p.2 := by
      simpa only [one_smul] using
        (hasDerivAt_const p.2 p.1).prodMk ((hasDerivAt_id' p.2).smul_const n.val)
    have hComponent :=
      (hEntry n 0 j.succ).differentiableAt_one.hasFDerivAt.comp_hasDerivAt p.2 hLine
    change HasDerivAt (fun ρ : ℝ => T ((p.1,ρ),n.val) j)
      (fderiv ℝ (fun z => h z 0 j.succ) (p.1,p.2 • n.val) (0,n.val)) p.2 at hComponent
    have hCurve : HasDerivAt (fun ρ : ℝ => ((p.1,ρ),n.val)) ((0,1),0) p.2 :=
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).prodMk (hasDerivAt_const p.2 n.val)
    have hRow := (hT n j).differentiableAt_one.hasFDerivAt.comp_hasDerivAt p.2 hCurve
    change HasDerivAt (fun ρ : ℝ => T ((p.1,ρ),n.val) j)
      (oddEnergy_partial T (0,1) (p,n.val) j) p.2 at hRow
    exact hRow.unique hComponent
  have hTime (n : Angle) (i j : Index) :
      HasDerivAt (fun t : ℝ => h (t,p.2 • n.val) i j)
        (fderiv ℝ (fun z => h z i j) (p.1,p.2 • n.val) (1,0)) p.1 := by
    have hLine : HasDerivAt (fun t : ℝ => (t,p.2 • n.val)) (1,0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (p.2 • n.val))
    exact (hEntry n i j).differentiableAt_one.hasFDerivAt.comp_hasDerivAt p.1 hLine
  have hDR (n : Angle) (j : Axis) :
      oddEnergy_partial R (1,0) (p,n.val) j =
        ∑ i : Axis, fderiv ℝ (fun z => h z i.succ j.succ) (p.1,p.2 • n.val) (1,0) * n.val i := by
    have hCurve : HasDerivAt (fun t : ℝ => ((t,p.2),n.val)) ((1,0),0) p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).prodMk (hasDerivAt_const p.1 n.val)
    have hSum : HasDerivAt (fun t : ℝ => R ((t,p.2),n.val) j)
        (∑ i : Axis,
          fderiv ℝ (fun z => h z i.succ j.succ) (p.1,p.2 • n.val) (1,0) * n.val i) p.1 :=
      HasDerivAt.fun_sum fun i _ => (hTime n i.succ j.succ).mul_const (n.val i)
    have hRow := (hR n j).differentiableAt_one.hasFDerivAt.comp_hasDerivAt p.1 hCurve
    change HasDerivAt (fun t : ℝ => R ((t,p.2),n.val) j)
      (oddEnergy_partial R (1,0) (p,n.val) j) p.1 at hRow
    exact hRow.unique hSum
  change DifferentiableAt ℝ (fun q => oddEnergy_projection H m T q / angular m) p ∧
    DifferentiableAt ℝ (fun q => oddEnergy_projection H m R q / angular m) p ∧ _
  have hTD := hDiff (A := T) hT
  have hRD := hDiff (A := R) hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [div_eq_inv_mul] using hTD.const_mul (angular m)⁻¹
  · simpa only [div_eq_inv_mul] using hRD.const_mul (angular m)⁻¹
  · change fderiv ℝ (fun q => oddEnergy_projection H m T q / angular m) p (0,1) = _
    simp_rw [div_eq_inv_mul]
    rw [fderiv_const_mul hTD, _root_.smul_apply, smul_eq_mul,
      oddEnergy_projection_fderiv H hm (A := T) hT (0,1)]
    simp only [oddEnergy_projection, oddEnergy_integrand, hDT]
  · change fderiv ℝ (fun q => oddEnergy_projection H m R q / angular m) p (1,0) = _
    simp_rw [div_eq_inv_mul]
    rw [fderiv_const_mul hRD, _root_.smul_apply, smul_eq_mul,
      oddEnergy_projection_fderiv H hm (A := R) hR (1,0)]
    simp only [oddEnergy_projection, oddEnergy_integrand, hDR]

end QG.Scalar.Fields
