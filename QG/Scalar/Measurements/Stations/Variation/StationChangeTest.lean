import QG.Scalar.Measurements.Stations.Variation.StationChangeAngular
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCartesian
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie

/-! The Cartesian mixed test with varying radial coefficients. -/

noncomputable section

open Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private coordinate_smooth rotationDeriv_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private stationChange_curl_rotation from QG.Scalar.Measurements.Stations.Variation.StationChangeRotation
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

set_option autoImplicit false

def stationChangeTest (H : Harmonics) (S : Finset ModeIndex)
    (a : ModeIndex → ℝ → ℝ) (i j : Axis) (x : Space3) : ℝ :=
  stationChangeAngular H S (fun m => a m ‖x‖) i j (‖x‖⁻¹ • x)

theorem stationChange_test (H : Harmonics) (S : Finset ModeIndex)
    (a : ModeIndex → ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (ha : ∀ m ∈ S, ContDiffAt ℝ 1 (a m) r)
    (i j : Axis) (n : Angle) :
    let F := stationChangeAngular H S (fun m => a m r)
    let G := stationChangeAngular H S (fun m => deriv (a m) r)
    let T := stationChangeTest H S a i j
    ContDiffAt ℝ 1 T (r • n.val) ∧ T (r • n.val) = F i j n.val ∧
      ∀ k : Axis, partialD T k (r • n.val) =
        n.val k * G i j n.val + flatFaceSpherePartial (F i j) k n.val / r := by
  intro F G T
  let x := r • n.val
  let R (y : Space3) : ℝ × Space3 := (‖y‖, ‖y‖⁻¹ • y)
  let C (m : ModeIndex) (y : Space3) : ℝ := y i * oddCurl (H.atMode m) y j
  let W (p : ℝ × Space3) := ∑ m ∈ S, a m p.1 * C m p.2
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hNorm : ‖x‖ = r := by
    change ‖r • n.val‖ = r
    rw [norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hNorm.trans_ne hr.ne')
  have hDirection : ‖x‖⁻¹ • x = n.val := by
    rw [hNorm]
    change r⁻¹ • (r • n.val) = n.val
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hRValue : R x = (r,n.val) := Prod.ext hNorm hDirection
  have hRSmooth : ContDiffAt ℝ 1 R x :=
    (contDiffAt_norm ℝ hx).prodMk
      (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)
  have hRDeriv (k : Axis) : fderiv ℝ R x (axis k) =
      (n.val k, r⁻¹ • (axis k - n.val k • n.val)) := by
    have hRay := (flatFaceCartesianToRay_smooth (m := 1) (p := ((0 : ℝ),x)) hx).differentiableAt_one
    have hEmbed := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).prodMk (hasFDerivAt_id x)
    have h := ((hRay.hasFDerivAt.fst.snd.prodMk hRay.hasFDerivAt.snd).comp x hEmbed).fderiv
    have hApply := congrArg (fun L : Space3 →L[ℝ] ℝ × Space3 => L (axis k)) h
    change fderiv ℝ R x (axis k) =
      ((fderiv ℝ flatFaceCartesianToRay (0,x) (0,axis k)).1.2,
        (fderiv ℝ flatFaceCartesianToRay (0,x) (0,axis k)).2) at hApply
    rw [hApply, flatFaceCartesianToRay_fderiv (p := ((0 : ℝ),x)) hx, hDirection, hNorm]
    simp [axis, EuclideanSpace.inner_single_right]
  have hExpand (b : ModeIndex → ℝ) :
      stationChangeAngular H S b i j = fun y => ∑ m ∈ S, b m * C m y := by
    funext y
    simp only [stationChangeAngular, Finset.mul_sum, C]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hTest : T = W ∘ R := by
    funext y
    change stationChangeAngular H S (fun m => a m ‖y‖) i j (‖y‖⁻¹ • y) = W (R y)
    rw [hExpand]
  have hC (m : ModeIndex) : ContDiff ℝ 1 (C m) := by
    refine (coordinate_smooth i 1).mul ?_
    rw [stationChange_curl_rotation]
    exact (rotationDeriv_smooth (m := 1) (H.smooth m.degree m.component 2) _ _).neg
  have hTerm (m : ModeIndex) (hm : m ∈ S) :
      ContDiffAt ℝ 1 (fun p : ℝ × Space3 => a m p.1 * C m p.2) (r,n.val) :=
    ((ha m hm).comp (r,n.val) contDiffAt_fst).mul
      ((hC m).contDiffAt.comp (r,n.val) contDiffAt_snd)
  have hWSmooth : ContDiffAt ℝ 1 W (r,n.val) := ContDiffAt.sum hTerm
  have hWDeriv (w : ℝ × Space3) : fderiv ℝ W (r,n.val) w =
      w.1 * G i j n.val + fderiv ℝ (F i j) n.val w.2 := by
    have hSummand (m : ModeIndex) (hm : m ∈ S) :
        fderiv ℝ (fun p : ℝ × Space3 => a m p.1 * C m p.2) (r,n.val) w =
          w.1 * (deriv (a m) r * C m n.val) + a m r * fderiv ℝ (C m) n.val w.2 := by
      have ha' := (ha m hm).differentiableAt_one
      have hC' : DifferentiableAt ℝ (C m) n.val := (hC m).contDiffAt.differentiableAt_one
      have hRadial : fderiv ℝ (fun p : ℝ × Space3 => a m p.1) (r,n.val) w =
          w.1 * deriv (a m) r := by
        have h := (ha'.hasDerivAt.hasFDerivAt.comp (r,n.val)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (r,n.val)))).fderiv
        exact congrArg (fun L : ℝ × Space3 →L[ℝ] ℝ => L w) h
      have hAngular : fderiv ℝ (fun p : ℝ × Space3 => C m p.2) (r,n.val) w =
          fderiv ℝ (C m) n.val w.2 := by
        change fderiv ℝ (C m ∘ Prod.snd) (r,n.val) w = _
        rw [fderiv_comp (r,n.val) hC' differentiableAt_snd]
        simp only [ContinuousLinearMap.comp_apply, fderiv_snd, ContinuousLinearMap.coe_snd']
      have hRadialDiff : DifferentiableAt ℝ (fun p : ℝ × Space3 => a m p.1) (r,n.val) :=
        ha'.comp (r,n.val) differentiableAt_fst
      have hAngularDiff : DifferentiableAt ℝ (fun p : ℝ × Space3 => C m p.2) (r,n.val) := by
        change DifferentiableAt ℝ (C m ∘ Prod.snd) (r,n.val)
        exact hC'.comp (r,n.val) (f := Prod.snd) differentiableAt_snd
      rw [fderiv_fun_mul hRadialDiff hAngularDiff]
      simp only [add_apply, smul_apply, smul_eq_mul, hRadial,hAngular]
      ring
    have hFrozen : fderiv ℝ (F i j) n.val w.2 = ∑ m ∈ S, a m r * fderiv ℝ (C m) n.val w.2 := by
      change fderiv ℝ (stationChangeAngular H S (fun m => a m r) i j) n.val w.2 = _
      rw [hExpand, fderiv_fun_sum (fun m _ =>
        ((hC m).contDiffAt.differentiableAt_one (x := n.val)).const_mul (a m r))]
      simp only [sum_apply, fderiv_const_mul
        ((hC _).contDiffAt.differentiableAt_one (x := n.val)), smul_apply,
        smul_eq_mul]
    have hRates : G i j n.val = ∑ m ∈ S, deriv (a m) r * C m n.val :=
      congrFun (hExpand (fun m => deriv (a m) r)) n.val
    change fderiv ℝ (fun p : ℝ × Space3 => ∑ m ∈ S, a m p.1 * C m p.2) (r,n.val) w = _
    rw [fderiv_fun_sum (fun m hm => (hTerm m hm).differentiableAt_one), hFrozen, hRates,
      Finset.mul_sum, ← Finset.sum_add_distrib, sum_apply]
    exact Finset.sum_congr rfl hSummand
  have hWAt : ContDiffAt ℝ 1 W (R x) := by rwa [hRValue]
  refine ⟨hTest.symm ▸ hWAt.comp x hRSmooth, ?_, ?_⟩
  · change stationChangeAngular H S (fun m => a m ‖x‖) i j (‖x‖⁻¹ • x) = F i j n.val
    rw [hDirection, hNorm]
  · intro k
    change fderiv ℝ T x (axis k) = _
    rw [hTest, fderiv_comp x hWAt.differentiableAt_one hRSmooth.differentiableAt_one,
      ContinuousLinearMap.comp_apply, hRValue, hWDeriv, hRDeriv, map_smul,
      flatFaceSpherePartial_apply_screen]
    simp only [screenAxis, smul_eq_mul, div_eq_mul_inv, mul_comm r⁻¹]

end QG.Scalar.Measurements.Stations
