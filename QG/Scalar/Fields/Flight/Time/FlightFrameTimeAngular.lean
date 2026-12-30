import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularCurl
import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Geometry QG.Scalar.Laboratory MeasureTheory
open Barriers (modes)
open scoped ContDiff

set_option autoImplicit false

open private angular_curl_adjoint from QG.Scalar.Measurements.NullFaces.Flux.FaceAngularCurl
open private crossMatrix_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private angularLaplace_iterate_coefficient from QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

def flightFrameTimeDiv (v : Axis → Function3) : Function3 :=
  flatFaceSphereDiv (fun j x => ∑ i : Axis, v i x * crossMatrix x i j)

private theorem flightFrameTimeCurrent_smooth {v : Axis → Function3}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (j : Axis) :
    ContDiff ℝ ∞ (fun x => ∑ i : Axis, v i x * crossMatrix x i j) :=
  ContDiff.sum fun i _ => (hv i).mul (crossMatrix_smooth i j)

private theorem flightFrameTimeDiv_smooth {v : Axis → Function3}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) : ContDiff ℝ ∞ (flightFrameTimeDiv v) := by
  let w (j : Axis) (x : Space3) := ∑ i : Axis, v i x * crossMatrix x i j
  have hw (j : Axis) : ContDiff ℝ ∞ (w j) := flightFrameTimeCurrent_smooth hv j
  refine contDiff_infty.mpr fun m => ?_
  have hp (i j : Axis) := partialD_smooth (m := m) (contDiff_infty.mp (hw i) (m + 1)) j
  have hpartial (i : Axis) : ContDiff ℝ m (fun x => flatFaceSpherePartial (w i) i x) :=
    (hp i i).sub ((coordinate_smooth i m).mul
      (ContDiff.sum fun j _ => (coordinate_smooth j m).mul (hp i j)))
  change ContDiff ℝ m (flatFaceSphereDiv w)
  unfold flatFaceSphereDiv
  exact (ContDiff.sum fun i _ => hpartial i).sub
    (contDiff_const.mul (ContDiff.sum fun i _ =>
      (coordinate_smooth i m).mul (contDiff_infty.mp (hw i) m)))

theorem flight_frame_time_angular {v : Axis → Function3}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : Angle, ‖(angularLaplace^[7]) (flightFrameTimeDiv v) n.val‖ ≤ M)
    (j : ModeIndex) :
    (angular j)^7 * |∫ n : Angle, ∑ i : Axis, v i n.val * oddCurl (modes.atMode j) n.val i ∂solid| ≤
      (solid.real Set.univ + 1) * M := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let w (j : Axis) (x : Space3) := ∑ i : Axis, v i x * crossMatrix x i j
  let Y (n : Angle) := modes.atMode j n.val
  let k : SolidHarmonicIndex := ⟨j.degree, j.component⟩
  have hw (j : Axis) : ContDiff ℝ 1 (w j) :=
    contDiff_infty.mp (flightFrameTimeCurrent_smooth hv j) 1
  have hcurl : solidCoefficient (flightFrameTimeDiv v) k =
      ∫ n : Angle, ∑ i : Axis, v i n.val * oddCurl (modes.atMode j) n.val i ∂solid := by
    change (∫ n : Angle, flatFaceSphereDiv w n.val * modes.atMode j n.val ∂solid) = _
    rw [flatFaceSphereDiv_adjoint (U := Set.univ) (f := modes.atMode j)
      isOpen_univ (Set.subset_univ _) (fun i => (hw i).contDiffOn)
      (modes.smooth j.degree j.component 1).contDiffOn, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun n =>
      angular_curl_adjoint n (fun i => v i n.val) (modes.atMode j))
  have hcoeff : solidCoefficient ((angularLaplace^[7]) (flightFrameTimeDiv v)) k =
      (angular j)^7 * solidCoefficient (flightFrameTimeDiv v) k :=
    angularLaplace_iterate_coefficient (flightFrameTimeDiv_smooth hv) k 7
  have hweight : 0 ≤ (ScalarModel.Null.angular j)^7 := by unfold ScalarModel.Null.angular; positivity
  rw [← hcurl, ← abs_of_nonneg hweight, ← abs_mul, ← hcoeff]
  have hY : Continuous Y := (modes.smooth j.degree j.component 0).continuous.comp continuous_subtype_val
  have hYInt : Integrable (fun n => Y n * Y n) solid :=
    (hY.mul hY).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hYNorm : (∫ n : Angle, Y n * Y n ∂solid) = 1 :=
    (modes.orthogonal j.degree j.degree j.component j.component).trans (ite_eq_left ⟨rfl, rfl⟩)
  change |∫ n : Angle, (angularLaplace^[7]) (flightFrameTimeDiv v) n.val * Y n ∂solid| ≤ _
  rw [← Real.norm_eq_abs]
  have hMajorant : Integrable (fun n => 1 + Y n * Y n) solid := (integrable_const 1).add hYInt
  refine (norm_integral_le_of_norm_le (hMajorant.mul_const M)
    (Filter.Eventually.of_forall fun n => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_eq_abs (Y n)]
    have hYBound : |Y n| ≤ 1 + Y n * Y n := by
      nlinarith only [sq_nonneg (|Y n| - 1), sq_abs (Y n), sq_nonneg (Y n)]
    exact mul_le_mul (h n) hYBound (abs_nonneg _) hM |>.trans_eq (mul_comm _ _)
  · rw [integral_mul_const, integral_add (integrable_const _) hYInt,
      integral_const, smul_eq_mul, mul_one, hYNorm]

end QG.Scalar.Fields
