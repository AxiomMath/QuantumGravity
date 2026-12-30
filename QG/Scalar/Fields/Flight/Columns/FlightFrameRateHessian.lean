import QG.Scalar.Fields.Flight.Columns.FlightFrameLagrangian
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead

/-! Exact rate and mixed blocks of the local Hessian used for both
the oscillatory auxiliary solve and the free generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff
open private rimPair rimRateForm_apply rimRateDensity rimRateDensity_hessian
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private value_coords_shift rate_entry_shift
  from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead
open private rateEntry_contDiffAt_coords from QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

theorem flight_frame_lagrangian_smooth (c : Constants) {p : Jet}
    (h : 0 < (DensityValues.ofCoords p.1).metric.det) :
    ContDiffAt ℝ ∞ (flightFrameLagrangian c) p := by
  apply contDiffAt_infty.mpr
  intro r
  have slot (i : RateIndex) : ContDiffAt ℝ r (fun z : Jet => z.2 i) p :=
    (ContinuousLinearMap.proj (R := ℝ) i : (RateIndex → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp
      p contDiffAt_snd
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((slot i).mul (slot j)).mul ((rateEntry_contDiffAt_coords c i j h r).comp p contDiffAt_fst)

private theorem frame_smooth_at (c : Constants) {H : DensityValues} (A : DensityRates)
    (h : 0 < H.metric.det) :
    ContDiffAt ℝ 2 (flightFrameLagrangian c) (H.coords,A.entry) := by
  have he : DensityValues.ofCoords H.coords = H := by cases H; rfl
  exact (flight_frame_lagrangian_smooth c (p := (H.coords,A.entry))
    (by simpa only [he] using h)).of_le (by norm_num)

theorem flight_frame_rate_hessian (c : Constants) {H : DensityValues}
    (h : 0 < H.metric.det) (A D E : DensityRates) :
    fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H.coords,A.entry) (0,D.entry) (0,E.entry) =
      densityRatePair c H D E + densityRatePair c H E D := by
  have he : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hp : 0 < (DensityValues.ofCoords H.coords).metric.det := by rwa [he]
  change fderiv ℝ (fderiv ℝ (rimRateDensity c)) _ _ _ = _
  rw [rimRateDensity_hessian c (p := (H.coords,A.entry)) hp]
  simp only [map_zero,zero_mul,add_zero,Finset.sum_const_zero,zero_add,rimRateForm_apply]
  exact add_comm _ _

private theorem frame_rate_slope (c : Constants) {H : DensityValues}
    (h : 0 < H.metric.det) (A D : DensityRates) :
    fderiv ℝ (flightFrameLagrangian c) (H.coords,A.entry) (0,D.entry) =
      densityRatePair c H A D + densityRatePair c H D A := by
  let p : Jet := (H.coords,A.entry)
  let u : Jet := (0,D.entry)
  let L := fun t : ℝ => p+t • u
  have hL : HasDerivAt L u 0 := by
    simpa only [L,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p
  have hf := ((frame_smooth_at c A h).differentiableAt (by norm_num)).hasFDerivAt
  have hActual := hf.comp_hasDerivAt_of_eq 0 hL (by simp [L,p])
  have hEq (t : ℝ) : flightFrameLagrangian c (L t) =
      densityRatePair c H A A + t * densityRatePair c H A D +
      t * (densityRatePair c H D A + t * densityRatePair c H D D) := by
    have ht : L t = (H.coords,(A.shiftBy D t).entry) := by simp [L,p,u,rate_entry_shift]
    rw [ht]
    change rimPair c H.coords _ _ = _
    rw [rimRateForm_apply,densityRatePair_affine_left,densityRatePair_affine_right,
      densityRatePair_affine_right]
  let d := densityRatePair c H
  have hid := hasDerivAt_id' (0:ℝ)
  have hPred := ((hid.mul_const (d A D)).const_add (d A A)).add
    (hid.mul ((hid.mul_const (d D D)).const_add (d D A)))
  simpa only [one_mul,zero_mul,add_zero,d] using
    (hActual.congr_of_eventuallyEq (.of_forall fun t => (hEq t).symm)).unique hPred

theorem flight_frame_value_hessian (c : Constants) {H : DensityValues}
    (h : 0 < H.metric.det) (A D : DensityRates) (V : DensityValues) :
    HasDerivAt (fun t => densityRatePair c (H.shiftBy V t) A D +
        densityRatePair c (H.shiftBy V t) D A)
      (fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (H.coords,A.entry)
        (V.coords,0) (0,D.entry)) 0 := by
  let p : Jet := (H.coords,A.entry)
  let u : Jet := (V.coords,0)
  let v : Jet := (0,D.entry)
  let L := fun t : ℝ => p+t • u
  have hL : HasDerivAt L u 0 := by
    simpa only [L,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p
  have ht (t : ℝ) : L t = ((H.shiftBy V t).coords,A.entry) := by
    simp [L,p,u,value_coords_shift]
  have hDiff := ((frame_smooth_at c A h).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hTest := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
    (hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp [L,p]))
  apply hTest.congr_of_eventuallyEq
  have hEq (U : DensityValues) : DensityValues.ofCoords U.coords = U := by cases U; rfl
  have hDet : ContinuousAt (fun t => ((H.shiftBy V t).metric).det) 0 := by
    have hCont := valueCoord_det_continuous.continuousAt.comp hL.continuousAt.fst
    simpa only [Function.comp_def,ht,hEq] using hCont
  have hNear := hDet.eventually (lt_mem_nhds (a := 0) (by simpa [DensityValues.shiftBy] using h))
  filter_upwards [hNear] with t hPos
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,ht]
  exact (frame_rate_slope c hPos A D).symm

end QG.Scalar.Fields
