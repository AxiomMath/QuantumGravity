import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjection
import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

/-! The solid-angle norm of a finite odd curl test. -/

noncomputable section

open MeasureTheory Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open private SeedMasterAmplitude.projection_gradient SeedMasterAmplitude.projection_curl_pair
  SeedMasterAmplitude.projection_mode_eq from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjection
open private QG.Scalar.Laboratory.oddEnergy_weight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

set_option autoImplicit false

local instance stationChangeSolidFinite : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance stationChangeAngleCompact : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

theorem stationChange_curl (H : Harmonics) (S : Finset ModeIndex)
    (hS : ∀ m ∈ S, m.type = .odd) (a : ModeIndex → ℝ) :
    (∫ n : Angle, ∑ i : Axis, (∑ m ∈ S, a m * oddCurl (H.atMode m) n.val i)^2 ∂solid) =
      ∑ m ∈ S, angular m * (a m)^2 := by
  let C (m : ModeIndex) (n : Angle) (i : Axis) : ℝ := oddCurl (H.atMode m) n.val i
  let P (j k : ModeIndex) (n : Angle) := (a j * a k) * ∑ i : Axis, C j n i * C k n i
  have hCurl (m : ModeIndex) (hm : m ∈ S) (i : Axis) : Continuous (fun n : Angle => C m n i) :=
    continuous_iff_continuousAt.mpr fun n =>
      (QG.Scalar.Laboratory.oddEnergy_weight_smooth H (hS m hm) n i).continuousAt.comp continuous_subtype_val.continuousAt
  have hInt (j : ModeIndex) (hj : j ∈ S) (k : ModeIndex) (hk : k ∈ S) : Integrable (P j k) solid := by
    have hCont : Continuous (P j k) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => (hCurl j hj i).mul (hCurl k hk i))
    exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPair (j : ModeIndex) (hj : j ∈ S) (k : ModeIndex) (hk : k ∈ S) :
      (∫ n : Angle, P j k n ∂solid) = if j = k then angular j * (a j)^2 else 0 := by
    have hMatch : (j.degree = k.degree ∧ j.component.val = k.component.val) ↔ j = k := by
      simpa only [hS j hj, hS k hk, true_and] using (SeedMasterAmplitude.projection_mode_eq (j := j) (k := k))
    simp only [P, C, integral_const_mul, SeedMasterAmplitude.projection_curl_pair,
      SeedMasterAmplitude.projection_gradient, hMatch]
    by_cases hEq : j = k
    · subst k
      simp only [ite_true, mul_one]
      ring
    · simp only [ite_eq_right hEq, mul_zero]
  have hExpand (n : Angle) :
      (∑ i : Axis, (∑ m ∈ S, a m * C m n i)^2) = ∑ j ∈ S, ∑ k ∈ S, P j k n := by
    calc
      _ = ∑ i : Axis, ∑ j ∈ S, ∑ k ∈ S, (a j * a k) * (C j n i * C k n i) := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp only [P, Finset.mul_sum]
  change (∫ n : Angle, ∑ i : Axis, (∑ m ∈ S, a m * C m n i)^2 ∂solid) = _
  rw [integral_congr_ae (Filter.Eventually.of_forall hExpand),
    integral_finsetSum _ (fun j hj => integrable_finsetSum _ (hInt j hj))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ (hInt j hj)]
  calc
    _ = ∑ k ∈ S, if j = k then angular j * (a j)^2 else 0 :=
      Finset.sum_congr rfl (hPair j hj)
    _ = _ := by simp [hj]

end QG.Scalar.Measurements.Stations
