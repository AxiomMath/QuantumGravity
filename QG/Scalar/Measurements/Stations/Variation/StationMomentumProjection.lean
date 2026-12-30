import QG.Scalar.Measurements.Stations.Variation.StationMomentumMixed

/-! Differentiation of the temporal and radial odd projections at the initial slice. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open private flatFaceSolid_hasFDerivAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimSolidDerivative
open private oddEnergy_integrand oddEnergy_integrand_smooth oddEnergy_projection
  oddEnergy_projection_fderiv oddEnergy_partial from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

set_option autoImplicit false

theorem stationMomentum_projection (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd)
    (h : Metric4) {O : Set ℝ} (hO : IsOpen O) (h₀ : (0:ℝ) ∈ O)
    (hs : ∀ i j, ContDiffOn ℝ 1 (fun z => h z i j) (Prod.fst ⁻¹' O)) (r : ℝ) :
    DifferentiableAt ℝ (stationMomentumTemporal H m h) (0,r) ∧
    DifferentiableAt ℝ (stationMomentumRadial H m h) (0,r) ∧
    fderiv ℝ (stationMomentumRadial H m h) (0,r) (1,0) =
      (∫ n : Angle, ∑ j : Axis, (∑ i : Axis,
        d4 (fun z => h z i.succ j.succ) 0 (0,r • n.val) * n.val i) *
          oddCurl (H.atMode m) n.val j ∂solid) / angular m := by
  let y (p : FlatFaceRayPoint) : Four := (p.1.1,p.1.2 • p.2)
  let T (p : FlatFaceRayPoint) (j : Axis) := h (y p) 0 j.succ
  let R (p : FlatFaceRayPoint) (j : Axis) := ∑ i : Axis, h (y p) i.succ j.succ * p.2 i
  have hy : ContDiff ℝ 1 y :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.smul contDiff_snd)
  have hEntry (n : Angle) (i j : Index) :
      ContDiffAt ℝ 1 (fun z => h z i j) (0,r • n.val) :=
    (hs i j).contDiffAt ((hO.preimage continuous_fst).mem_nhds h₀)
  have hPull (n : Angle) (i j : Index) :
      ContDiffAt ℝ 1 (fun p => h (y p) i j) ((0,r),n.val) := by
    have hAt : ContDiffAt ℝ 1 (fun z => h z i j) (y ((0,r),n.val)) := hEntry n i j
    exact hAt.comp ((0,r),n.val) hy.contDiffAt
  have hT (n : Angle) (j : Axis) : ContDiffAt ℝ 1 (fun p => T p j) ((0,r),n.val) :=
    hPull n 0 j.succ
  have hR (n : Angle) (j : Axis) : ContDiffAt ℝ 1 (fun p => R p j) ((0,r),n.val) :=
    ContDiffAt.sum fun i _ => (hPull n i.succ j.succ).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp ((0,r),n.val) contDiffAt_snd)
  have hDiff {A : FlatFaceRayPoint → Axis → ℝ}
      (hA : ∀ n : Angle, ∀ j, ContDiffAt ℝ 1 (fun p => A p j) ((0,r),n.val)) :
      DifferentiableAt ℝ (oddEnergy_projection H m A) (0,r) :=
    (flatFaceSolid_hasFDerivAt fun n => oddEnergy_integrand_smooth H hm n (hA n)).differentiableAt
  have hTime (n : Angle) (i j : Index) :
      HasDerivAt (fun t : ℝ => h (t,r • n.val) i j)
        (d4 (fun z => h z i j) 0 (0,r • n.val)) 0 := by
    have hLine : HasDerivAt (fun t : ℝ => (t,r • n.val)) (1,0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (r • n.val))
    exact (hEntry n i j).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hLine
  have hDR (n : Angle) (j : Axis) :
      oddEnergy_partial R (1,0) ((0,r),n.val) j =
        ∑ i : Axis, d4 (fun z => h z i.succ j.succ) 0 (0,r • n.val) * n.val i := by
    have hCurve : HasDerivAt (fun t : ℝ => ((t,r),n.val)) ((1,0),0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 r)).prodMk (hasDerivAt_const 0 n.val)
    have hSum : HasDerivAt (fun t : ℝ => R ((t,r),n.val) j)
        (∑ i : Axis, d4 (fun z => h z i.succ j.succ) 0 (0,r • n.val) * n.val i) 0 :=
      HasDerivAt.fun_sum fun i _ => (hTime n i.succ j.succ).mul_const (n.val i)
    have hRow := (hR n j).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hCurve
    change HasDerivAt (fun t : ℝ => R ((t,r),n.val) j)
      (oddEnergy_partial R (1,0) ((0,r),n.val) j) 0 at hRow
    exact hRow.unique hSum
  change DifferentiableAt ℝ (fun q => oddEnergy_projection H m T q / angular m) (0,r) ∧
    DifferentiableAt ℝ (fun q => oddEnergy_projection H m R q / angular m) (0,r) ∧ _
  have hTD := hDiff (A := T) hT
  have hRD := hDiff (A := R) hR
  refine ⟨?_, ?_, ?_⟩
  · simpa only [div_eq_inv_mul] using hTD.const_mul (angular m)⁻¹
  · simpa only [div_eq_inv_mul] using hRD.const_mul (angular m)⁻¹
  · change fderiv ℝ (fun q => oddEnergy_projection H m R q / angular m) (0,r) (1,0) = _
    simp_rw [div_eq_inv_mul]
    rw [fderiv_const_mul hRD, _root_.smul_apply, smul_eq_mul,
      oddEnergy_projection_fderiv H hm (A := R) hR (1,0)]
    simp only [oddEnergy_projection, oddEnergy_integrand, hDR]

end QG.Scalar.Measurements.Stations
