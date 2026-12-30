import QG.Scalar.Measurements.Stations.Variation.StationChangeAngular
import QG.Scalar.Measurements.Stations.Variation.StationChangeMixed

/-! The Cartesian momentum test paired with the radial mixed coefficients. -/

noncomputable section

open MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open private polar_ball rotationDeriv_smooth solid_continuous_integrable
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private stationChange_curl_rotation from QG.Scalar.Measurements.Stations.Variation.StationChangeRotation

set_option autoImplicit false

theorem stationMomentum_integral {b : ℝ} (hb : 0 < b)
    (H : Harmonics) (S : Finset ModeIndex) (hS : ∀ m ∈ S, m.type = .odd)
    (P : Metric3) (hP : ∀ i j, Continuous (fun x => P x i j))
    (a : ModeIndex → ℝ → ℝ) (ha : ∀ m ∈ S, ContinuousOn (a m) (Icc 0 b))
    (T : Axis → Axis → Space3 → ℝ) (hT : ∀ i j, Continuous (T i j))
    (hs : ∀ i j x, b ≤ ‖x‖ → T i j x = 0)
    (he : ∀ r ∈ Ioo 0 b, ∀ n : Angle, ∀ i j, T i j (r • n.val) =
      stationChangeAngular H S (fun m => a m r) i j n.val) :
    (∫ x : Space3, ∑ i : Axis, ∑ j : Axis, P x i j * T i j x) =
      ∑ m ∈ S, ∫ r in (0:ℝ)..b, r^2 * angular m * a m r * stationChangeMixed H m P r := by
  let F (x : Space3) := ∑ i : Axis, ∑ j : Axis, P x i j * T i j x
  let C (m : ModeIndex) (r : ℝ) (n : Space3) :=
    ∑ j : Axis, (∑ i : Axis, P (r • n) i j * n i) * oddCurl (H.atMode m) n j
  have hF : Continuous F :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => (hP i j).mul (hT i j)
  have hOutside (x : Space3) (hx : x ∉ ball (0 : Space3) b) : F x = 0 := by
    have hxb : b ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hx)
    simp [F, fun i j => hs i j x hxb]
  have hPolar := polar_ball hF hb
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hOutside] at hPolar
  change (∫ x, F x) = _
  rw [hPolar, intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo]
  have hM := (stationChange_mixed H S hS P hP).1
  have hRadial (m : ModeIndex) (hm : m ∈ S) :
      IntegrableOn (fun r => r^2 * angular m * a m r * stationChangeMixed H m P r) (Ioo 0 b) := by
    have hCont : ContinuousOn (fun r => r^2 * angular m * a m r * stationChangeMixed H m P r)
        (Icc 0 b) :=
      (((continuous_id.pow 2).mul continuous_const).continuousOn.mul (ha m hm)).mul
        (hM m hm).continuousOn
    exact (hCont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← integral_finsetSum S hRadial]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hCurl (m : ModeIndex) (j : Axis) : Continuous (fun x => oddCurl (H.atMode m) x j) := by
    rw [stationChange_curl_rotation]
    exact (rotationDeriv_smooth (m := 0) (H.smooth m.degree m.component 1) _ _).continuous.neg
  have hSite : Continuous (fun n : Space3 => r • n) := continuous_id.const_smul r
  have hC (m : ModeIndex) : Continuous (C m r) :=
    continuous_finsetSum Finset.univ fun j _ =>
      (continuous_finsetSum Finset.univ fun i _ =>
        ((hP i j).comp hSite).mul
          (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i)).mul (hCurl m j)
  have hExpand (n : Angle) : F (r • n.val) = ∑ m ∈ S, a m r * C m r n.val := by
    let E (i j : Axis) (m : ModeIndex) :=
      P (r • n.val) i j * n.val i * (a m r * oddCurl (H.atMode m) n.val j)
    calc
      _ = ∑ i : Axis, ∑ j : Axis, ∑ m ∈ S, E i j m := by
        simp only [F, he r hr n, stationChangeAngular, E, ← mul_assoc, Finset.mul_sum]
      _ = ∑ i : Axis, ∑ m ∈ S, ∑ j : Axis, E i j m :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        simp only [C, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          unfold E
          ring
  have hInt (m : ModeIndex) (_ : m ∈ S) :
      Integrable (fun n : Angle => a m r * C m r n.val) solid :=
    solid_continuous_integrable (continuous_const.mul (hC m))
  dsimp only
  rw [integral_congr_ae (.of_forall hExpand), integral_finsetSum S hInt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hAngular : angular m ≠ 0 := by
    have hDegree : (2 : ℝ) ≤ m.degree := by exact_mod_cast m.high (by simp [hS m hm])
    unfold angular
    positivity
  rw [integral_const_mul]
  change r^2 * (a m r * (∫ n : Angle, C m r n.val ∂solid)) =
    r^2 * angular m * a m r * ((∫ n : Angle, C m r n.val ∂solid) / angular m)
  field_simp [hAngular]

end QG.Scalar.Measurements.Stations
