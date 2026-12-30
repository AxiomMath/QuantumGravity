import QG.Scalar.Measurements.Stations.Variation.StationChangeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The Cartesian test and its first derivatives on the initial ball. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private coordinate_smooth rotationDeriv_smooth solid_continuous_integrable polar_ball
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private stationChange_curl_rotation from QG.Scalar.Measurements.Stations.Variation.StationChangeRotation
open private flatFaceSpherePartial_smooth from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint

set_option autoImplicit false

local instance stationMomentumSolidFinite : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance stationMomentumAngleCompact : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private theorem stationMomentum_angular_smooth (H : Harmonics) (S : Finset ModeIndex)
    (d : ModeIndex → ℝ) (i j : Axis) : ContDiff ℝ 1 (stationChangeAngular H S d i j) := by
  refine (coordinate_smooth i 1).mul (ContDiff.sum fun m _ => contDiff_const.mul ?_)
  rw [stationChange_curl_rotation]
  exact (rotationDeriv_smooth (m := 1) (H.smooth m.degree m.component 2) _ _).neg

private theorem stationMomentum_sphere_energy (H : Harmonics) (S : Finset ModeIndex)
    (hS : ∀ m ∈ S, m.type = .odd) (a : ModeIndex → ℝ → ℝ)
    {r : ℝ} (hr : 0 < r) (ha : ∀ m ∈ S, ContDiffAt ℝ 1 (a m) r)
    (hEnergy : Continuous (fun x : Space3 => ∑ i : Axis, ∑ j : Axis,
      ((stationChangeTest H S a i j x)^2 +
        ∑ k : Axis, (partialD (stationChangeTest H S a i j) k x)^2))) :
    (∫ n : Angle, ∑ i : Axis, ∑ j : Axis,
      ((stationChangeTest H S a i j (r • n.val))^2 +
        ∑ k : Axis, (partialD (stationChangeTest H S a i j) k (r • n.val))^2) ∂solid) ≤
      (∑ m ∈ S, angular m * (a m r)^2) + 2 * (∑ m ∈ S, angular m * (deriv (a m) r)^2) +
        (2 / r^2) * (10 * ∑ m ∈ S, (angular m)^2 * (a m r)^2) := by
  let T := stationChangeTest H S a
  let F := stationChangeAngular H S (fun m => a m r)
  let G := stationChangeAngular H S (fun m => deriv (a m) r)
  let D (i j k : Axis) := flatFaceSpherePartial (F i j) k
  let M (U : Axis → Axis → Space3 → ℝ) (x : Space3) := ∑ i : Axis, ∑ j : Axis, (U i j x)^2
  let A (x : Space3) := ∑ i : Axis, ∑ j : Axis, ∑ k : Axis, (D i j k x)^2
  have hPointwise (n : Angle) :
      (∑ i : Axis, ∑ j : Axis,
        ((T i j (r • n.val))^2 + ∑ k : Axis, (partialD (T i j) k (r • n.val))^2)) ≤
        M F n.val + 2 * M G n.val + (2 / r^2) * A n.val := by
    have hUnit : (∑ k : Axis, (n.val k)^2) = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp n.property, one_pow]
    have hRow (i j : Axis) :
        (∑ k : Axis, (partialD (T i j) k (r • n.val))^2) ≤
          2 * (G i j n.val)^2 + (2 / r^2) * ∑ k : Axis, (D i j k n.val)^2 := by
      have hRadial : (∑ k : Axis, (n.val k * G i j n.val)^2) = (G i j n.val)^2 := by
        simp only [mul_pow, ← Finset.sum_mul, hUnit, one_mul]
      have hAngular : (∑ k : Axis, (D i j k n.val / r)^2) =
          (∑ k : Axis, (D i j k n.val)^2) / r^2 := by
        simp only [div_pow, Finset.sum_div]
      calc
        _ ≤ ∑ k : Axis, 2 * ((n.val k * G i j n.val)^2 + (D i j k n.val / r)^2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [show partialD (T i j) k (r • n.val) = _ from (stationChange_test H S a hr ha i j n).2.2 k]
          nlinarith [sq_nonneg (n.val k * G i j n.val - D i j k n.val / r)]
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hRadial, hAngular]
          ring
    calc
      _ ≤ ∑ i : Axis, ∑ j : Axis,
          ((F i j n.val)^2 + (2 * (G i j n.val)^2 + (2 / r^2) * ∑ k : Axis, (D i j k n.val)^2)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hValue : T i j (r • n.val) = F i j n.val :=
          (stationChange_test H S a hr ha i j n).2.1
        rw [hValue]
        exact add_le_add le_rfl (hRow i j)
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, M, A, add_assoc]
  have hMassCont (d : ModeIndex → ℝ) : Continuous (M (stationChangeAngular H S d)) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
      (stationMomentum_angular_smooth H S d i j).continuous.pow 2
  have hAngleCont : Continuous A :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
      continuous_finsetSum Finset.univ fun k _ =>
        (flatFaceSpherePartial_smooth (m := 0) (stationMomentum_angular_smooth H S _ i j) k).continuous.pow 2
  have hFInt := solid_continuous_integrable (hMassCont (fun m => a m r))
  have hGInt := solid_continuous_integrable (hMassCont (fun m => deriv (a m) r))
  have hAInt := solid_continuous_integrable hAngleCont
  have hRay : Continuous (fun x : Space3 => r • x) := by fun_prop
  have hTInt := solid_continuous_integrable (hEnergy.comp hRay)
  obtain ⟨hFNorm,hAngle⟩ := stationChange_angular H S hS (fun m => a m r)
  have hGNorm := (stationChange_angular H S hS (fun m => deriv (a m) r)).1
  have hIntegral := integral_mono hTInt ((hFInt.add (hGInt.const_mul 2)).add (hAInt.const_mul (2 / r^2)))
    hPointwise
  change (∫ n : Angle, ∑ i : Axis, ∑ j : Axis,
      ((T i j (r • n.val))^2 + ∑ k : Axis, (partialD (T i j) k (r • n.val))^2) ∂solid) ≤
    (∫ n : Angle, (M F n.val + 2 * M G n.val) + (2 / r^2) * A n.val ∂solid) at hIntegral
  have hSplitAngle :
      (∫ n : Angle, (M F n.val + 2 * M G n.val) + (2 / r^2) * A n.val ∂solid) =
      (∫ n : Angle, M F n.val + 2 * M G n.val ∂solid) +
        (∫ n : Angle, (2 / r^2) * A n.val ∂solid) :=
    integral_add (hFInt.add (hGInt.const_mul 2)) (hAInt.const_mul (2 / r^2))
  have hSplitRadial : (∫ n : Angle, M F n.val + 2 * M G n.val ∂solid) =
      (∫ n : Angle, M F n.val ∂solid) + (∫ n : Angle, 2 * M G n.val ∂solid) :=
    integral_add hFInt (hGInt.const_mul 2)
  rw [hSplitAngle, hSplitRadial, integral_const_mul, integral_const_mul] at hIntegral
  have hFRead : (∫ n : Angle, M F n.val ∂solid) = ∑ m ∈ S, angular m * (a m r)^2 := hFNorm
  have hGRead : (∫ n : Angle, M G n.val ∂solid) = ∑ m ∈ S, angular m * (deriv (a m) r)^2 := hGNorm
  rw [hFRead,hGRead] at hIntegral
  have hARead : (∫ n : Angle, A n.val ∂solid) ≤
      10 * ∑ m ∈ S, (angular m)^2 * (a m r)^2 := hAngle
  exact hIntegral.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hARead (by positivity)))

theorem stationMomentum_gradient {b : ℝ} (hb : 0 < b)
    (H : Harmonics) (S : Finset ModeIndex) (hS : ∀ m ∈ S, m.type = .odd)
    (a : ModeIndex → ℝ → ℝ)
    (ha : ∀ m ∈ S, ContDiff ℝ 1 (a m) ∧ tsupport (a m) ⊆ Ioo 0 b) :
    let T := stationChangeTest H S a
    (∀ i j, ContDiff ℝ 1 (T i j) ∧ HasCompactSupport (T i j) ∧
      ∀ x, b ≤ ‖x‖ → T i j x = 0) ∧
    (∫ x : Space3, ∑ i : Axis, ∑ j : Axis,
      ((T i j x)^2 + ∑ k : Axis, (partialD (T i j) k x)^2)) ≤
      ∑ m ∈ S, ∫ r in (0:ℝ)..b,
        r^2 * angular m * ((a m r)^2 + 2 * (deriv (a m) r)^2) +
          20 * (angular m)^2 * (a m r)^2 := by
  intro T
  have hGerm (i j : Axis) (x : Space3) (hx : ‖x‖ ∉ Ioo 0 b) :
      T i j =ᶠ[𝓝 x] fun _ => 0 := by
    have hRadial : ∀ᶠ r : ℝ in 𝓝 ‖x‖, ∀ m ∈ S, a m r = 0 :=
      (eventually_all_finset S).mpr fun m hm =>
        notMem_tsupport_iff_eventuallyEq.mp fun hs => hx ((ha m hm).2 hs)
    filter_upwards [continuous_norm.continuousAt.eventually hRadial] with y hy
    change stationChangeTest H S a i j y = 0
    unfold stationChangeTest stationChangeAngular
    suffices (∑ m ∈ S, a m ‖y‖ * oddCurl (H.atMode m) (‖y‖⁻¹ • y) j) = 0 by
      rw [this, mul_zero]
    exact Finset.sum_eq_zero fun m hm => by rw [hy m hm, zero_mul]
  have hOuter (i j : Axis) (x : Space3) (hx : b ≤ ‖x‖) : T i j x = 0 :=
    (hGerm i j x fun h => hx.not_gt h.2).eq_of_nhds
  have hSmooth (i j : Axis) : ContDiff ℝ 1 (T i j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq (hGerm i j 0 (by simp))
    · have hr := norm_pos_iff.mpr hx
      let n : Angle := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])⟩
      have hRay : ‖x‖ • n.val = x := by
        change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hAt := (stationChange_test H S a hr (fun m hm => (ha m hm).1.contDiffAt) i j n).1
      rwa [hRay] at hAt
  refine ⟨fun i j => ⟨hSmooth i j, ?_, hOuter i j⟩, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b) fun x hx => ?_
    exact hOuter i j x (le_of_lt (lt_of_not_ge (by simpa only [mem_closedBall, dist_zero_right] using hx)))
  let E (x : Space3) := ∑ i : Axis, ∑ j : Axis,
    ((T i j x)^2 + ∑ k : Axis, (partialD (T i j) k x)^2)
  have hEnergy : Continuous E :=
    continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
      ((hSmooth i j).continuous.pow 2).add (continuous_finsetSum Finset.univ fun k _ =>
        ((partialD_smooth (m := 0) (hSmooth i j) k).continuous.pow 2))
  have hEnergyZero (x : Space3) (hx : x ∉ ball 0 b) : E x = 0 := by
    have hx' : b ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hx)
    have hPartial (i j k : Axis) : partialD (T i j) k x = 0 := by
      have h := hGerm i j x (fun h => hx'.not_gt h.2)
      simp only [partialD, h.fderiv_eq (𝕜 := ℝ), fderiv_const_apply,
        zero_apply]
    simp only [E, hOuter _ _ x hx', hPartial, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero]
  let J (r : ℝ) := r^2 * ∫ n : Angle, E (r • n.val) ∂solid
  have hJCont : Continuous J := by
    have h := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun (r : ℝ) (n : Angle) => E (r • n.val))
      (hEnergy.comp (continuous_fst.smul continuous_snd.subtype_val))
      (isCompact_univ : IsCompact (univ : Set Angle))
    simp only [setIntegral_univ] at h
    exact (continuous_id.pow 2).mul h
  let Q (m : ModeIndex) (r : ℝ) :=
    r^2 * angular m * ((a m r)^2 + 2 * (deriv (a m) r)^2) + 20 * (angular m)^2 * (a m r)^2
  have hQCont (m : ModeIndex) (hm : m ∈ S) : Continuous (Q m) :=
    (((continuous_id.pow 2).mul continuous_const).mul
      (((ha m hm).1.continuous.pow 2).add
        (continuous_const.mul ((ha m hm).1.continuous_deriv_one.pow 2)))).add
      (continuous_const.mul ((ha m hm).1.continuous.pow 2))
  have hCompare (r : ℝ) (hr : r ∈ Ioo 0 b) : J r ≤ ∑ m ∈ S, Q m r := by
    have hSphere := stationMomentum_sphere_energy H S hS a hr.1
      (fun m hm => (ha m hm).1.contDiffAt) hEnergy
    calc
      _ ≤ r^2 * ((∑ m ∈ S, angular m * (a m r)^2) +
          2 * (∑ m ∈ S, angular m * (deriv (a m) r)^2) +
          (2 / r^2) * (10 * ∑ m ∈ S, (angular m)^2 * (a m r)^2)) :=
        mul_le_mul_of_nonneg_left hSphere (sq_nonneg r)
      _ = r^2 * (∑ m ∈ S, angular m * (a m r)^2) +
          (2 * r^2) * (∑ m ∈ S, angular m * (deriv (a m) r)^2) +
          20 * ∑ m ∈ S, (angular m)^2 * (a m r)^2 := by
        field_simp [hr.1.ne']
        ring
      _ = _ := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Q]
        exact Finset.sum_congr rfl fun m _ => by ring
  change (∫ x : Space3, E x) ≤ ∑ m ∈ S, ∫ r in (0:ℝ)..b, Q m r
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hEnergyZero, polar_ball hEnergy hb,
    ← intervalIntegral.integral_finsetSum (fun m hm => (hQCont m hm).intervalIntegrable 0 b)]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hb.le (hJCont.intervalIntegrable 0 b)
    ((continuous_finsetSum S hQCont).intervalIntegrable 0 b) hCompare

end QG.Scalar.Measurements.Stations
