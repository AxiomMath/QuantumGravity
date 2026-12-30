import QG.Scalar.Measurements.Stations.Variation.StationChangeMixed
import QG.Scalar.Measurements.Stations.Variation.StationMomentumShift

/-! Cancellation of the odd shift in the original-coordinate mixed read. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open QG.Geometry (partialD_smooth)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory (seedOddCurl_contDiffAt)
open private seedOddCurl_tangent from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

set_option autoImplicit false

theorem stationMomentum_cancellation
    (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd)
    (V : Vector3) (hV : ∀ i, ContDiff ℝ 1 (V i))
    (P : Metric3) (hP : ∀ i j, Continuous (fun x => P x i j))
    (U : Metric3) (f : Function3) {r k C : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hU : ∀ n : Angle, ∀ i j : Axis, let x := r • n.val
      U x i j = C * P x i j + (f x * kr i j +
        k * (partialD (V j) i x + partialD (V i) j x))) :
    let X := oddCurl (H.atMode m)
    HasDerivAt (fun s => (∫ n : Angle, ∑ j : Axis,
      V j (s • n.val) * X n.val j ∂solid) / (s * angular m))
      ((stationChangeMixed H m U r - C * stationChangeMixed H m P r) / (r * k)) r := by
  intro X
  let S : Metric3 := fun x => Matrix.of fun i j =>
    partialD (V j) i x + partialD (V i) j x
  let F (A : Metric3) (n : Angle) :=
    ∑ j : Axis, (∑ i : Axis, A (r • n.val) i j * n.val i) * X n.val j
  have hS (i j : Axis) : Continuous (fun x => S x i j) :=
    (partialD_smooth (m := 0) (hV j) i).continuous.add
      (partialD_smooth (m := 0) (hV i) j).continuous
  have hReadInt {A : Metric3} (hA : ∀ i j, Continuous (fun x => A x i j)) :
      Integrable (F A) solid := by
    let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    have hPoint : Continuous (fun n : Angle => r • n.val) :=
      (continuous_const : Continuous (fun _ : Angle => r)).smul continuous_subtype_val
    have hNormal (i : Axis) : Continuous (fun n : Angle => n.val i) :=
      (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).comp continuous_subtype_val
    have hX (j : Axis) : Continuous (fun n : Angle => X n.val j) :=
      (continuous_iff_continuousAt.mpr fun x =>
        (seedOddCurl_contDiffAt H m j x).continuousAt).comp continuous_subtype_val
    have hF : Continuous (F A) := continuous_finsetSum _ fun j _ =>
      (continuous_finsetSum _ fun i _ => ((hA i j).comp hPoint).mul (hNormal i)).mul (hX j)
    exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTrace (n : Angle) :
      (∑ j : Axis, (∑ i : Axis, kr i j * n.val i) * X n.val j) = 0 := by
    have hNormal (j : Axis) : (∑ i : Axis, kr i j * n.val i) = n.val j := by
      simp [kr, ite_mul]
    simp only [hNormal]
    exact seedOddCurl_tangent (H.atMode m) (mem_sphere_zero_iff_norm.mp n.property)
  have hPointwise (n : Angle) : F U n = C * F P n + k * F S n := by
    have hEntry (i j : Axis) :
        U (r • n.val) i j = C * P (r • n.val) i j +
          (f (r • n.val) * kr i j + k * S (r • n.val) i j) := hU n i j
    simp only [F, hEntry, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      hTrace, mul_zero, zero_add]
  have hMixed : stationChangeMixed H m U r =
      C * stationChangeMixed H m P r + k * stationChangeMixed H m S r := by
    change (∫ n, F U n ∂solid) / angular m =
      C * ((∫ n, F P n ∂solid) / angular m) + k * ((∫ n, F S n ∂solid) / angular m)
    rw [integral_congr_ae (ae_of_all solid hPointwise),
      integral_add ((hReadInt hP).const_mul C) ((hReadInt hS).const_mul k),
      integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc]
  rw [hMixed, add_sub_cancel_left, mul_comm r k, mul_div_mul_left _ _ hk.ne']
  simpa only [stationChangeMixed, S, Matrix.of_apply, div_div, mul_comm (angular m) r] using
    stationMomentum_shift H m hm V hV hr

end QG.Scalar.Measurements.Stations
