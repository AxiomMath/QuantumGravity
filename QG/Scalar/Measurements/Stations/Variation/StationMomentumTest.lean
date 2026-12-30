import QG.Scalar.Measurements.Stations.Variation.StationMomentumApprox
import QG.Scalar.Measurements.Stations.Variation.StationMomentumGradient
import QG.Scalar.Measurements.Stations.Variation.StationMomentumIntegral
import QG.Scalar.Measurements.Stations.Variation.StationMomentumMode

/-! Pass the Cartesian dual estimate to the zero-extended velocity slot.
The single bound on the whole finite list is taken before the annular limit. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Inhomogeneous H⁻¹ bound, tested against real compact C¹ tensors. -/
def StationMomentumDual (P : Metric3) (A : ℝ) : Prop :=
  ∀ T : Axis → Axis → Space3 → ℝ, (∀ i j, ContDiff ℝ 1 (T i j) ∧ HasCompactSupport (T i j)) →
    |∫ x : Space3, ∑ i : Axis, ∑ j : Axis, P x i j * T i j x| ≤
      A * Real.sqrt (∫ x : Space3, ∑ i : Axis, ∑ j : Axis,
        ((T i j x)^2 + ∑ k : Axis, (partialD (T i j) k x)^2))

/-- Testing by the mixed tensor uses the first time jet at angular
denominator power two. This pays for its full spatial derivative. -/
theorem stationMomentum_test {b R L A : ℝ} (hb : 0 < b) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (K : ℝ → ℝ) (hK : ∀ r ∈ Icc 0 b,
      ContDiffAt ℝ 1 K r ∧ |K r| ≤ R ∧ |deriv K r| ≤ R)
    (H : Harmonics) (S : Finset ModeIndex) (hS : ∀ m ∈ S, m.type = .odd)
    (P : Metric3) (hP : ∀ i j, Continuous (fun x => P x i j)) (hDual : StationMomentumDual P A)
    {J : ModeIndex → QuotientPoint → ℝ} (hJ : StationVarySlice b J)
    (hL : StationVaryForm b J 1 2 L) :
    |∑ m ∈ S, ∫ r in (0:ℝ)..b, r^2 * K r * Real.sqrt (angular m/(angular m-2)) *
      stationChangeMixed H m P r * stationWaveTime (J m) 1 (0,r)| ≤
      10 * b * R * A * Real.sqrt (2*L) := by
  let U (m : ModeIndex) (r : ℝ) := r^2 * K r * Real.sqrt (angular m/(angular m-2)) *
    stationChangeMixed H m P r
  have hCont : ContinuousOn K (Icc 0 b) := fun r hr => (hK r hr).1.continuousAt.continuousWithinAt
  have hU (m : ModeIndex) (hm : m ∈ S) : ContinuousOn (U m) (Icc 0 b) :=
    (((continuousOn_id.pow 2).mul hCont).mul continuousOn_const).mul
      (((stationChange_mixed H S hS P hP).1 m hm).continuousOn)
  choose! g hg hLim hEnergy using fun m hm => stationMomentum_approx hb hJ hL m (U m) (hU m hm)
  let E (m : ModeIndex) := stationWaveCut b 0 0 m (J m) 1
  let d (m : ModeIndex) := (1+(m.degree:ℝ))^2
  let C := 100 * b^2 * R^2
  let B (s : ℝ) := A * Real.sqrt (∑ m ∈ S, C * (2 * E m + s) / d m)
  let ε (i : ℕ) := 1 / ((i:ℝ)+1)
  have hLimit : Tendsto (fun i => B (ε i)) atTop (𝓝 (B 0)) := by
    have hB : Continuous B := by unfold B; fun_prop
    exact (hB.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hCost : B 0 ≤ 10 * b * R * A * Real.sqrt (2*L) := by
    have hSum : Summable (fun m => E m / d m) ∧ (∑' m, E m / d m) ≤ L := hL.2
    have hFin : (∑ m ∈ S, E m / d m) ≤ L :=
      (hSum.1.sum_le_tsum S fun m _ => div_nonneg (hL.1 m).2 (sq_nonneg _)).trans hSum.2
    have hC : 0 ≤ C := by unfold C; positivity
    have he : (∑ m ∈ S, C * (2 * E m + 0) / d m) ≤ (10*b*R)^2 * (2*L) := by
      calc
        _ = C * (2 * ∑ m ∈ S, E m / d m) := by
          simp only [Finset.mul_sum,add_zero,mul_div_assoc]
        _ ≤ C * (2*L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFin zero_le_two) hC
        _ = _ := by unfold C; ring
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hA).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ 10*b*R)]
    ring
  refine le_trans ?_ hCost
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum S hLim).abs hLimit fun i => ?_
  let a (m : ModeIndex) := stationMomentumMode K (g m i) m
  let T := stationChangeTest H S a
  have hMode (m : ModeIndex) (hm : m ∈ S) :=
    stationMomentum_mode hb hR K hK (g m i) (hg m hm i).1 (hg m hm i).2 m (hS m hm)
  obtain ⟨hT,hGrad⟩ := stationMomentum_gradient hb H S hS a
    (fun m hm => ⟨(hMode m hm).1,(hMode m hm).2.1⟩)
  have hEq : (∫ x : Space3, ∑ j : Axis, ∑ k : Axis, P x j k * T j k x) =
      ∑ m ∈ S, ∫ r in (0:ℝ)..b, U m r * g m i r := by
    rw [stationMomentum_integral hb H S hS P hP a (fun m hm =>
      (hMode m hm).1.continuous.continuousOn) T (fun j k => (hT j k).1.continuous)
      (fun j k => (hT j k).2.2) (fun r hr n j k => (stationChange_test H S a hr.1
        (fun m hm => (hMode m hm).1.contDiffAt) j k n).2.1)]
    refine Finset.sum_congr rfl fun m hm => intervalIntegral.integral_congr fun r _ => ?_
    have hl : (2:ℝ) ≤ m.degree := by exact_mod_cast m.high (by simp [hS m hm])
    have hPos : 0 < angular m := by unfold angular; positivity
    dsimp only [U,a,stationMomentumMode]
    field_simp [hPos.ne']
  rw [← hEq]
  refine (hDual T (fun j k => ⟨(hT j k).1,(hT j k).2.1⟩)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hGrad.trans ?_)) hA)
  refine Finset.sum_le_sum fun m hm => (hMode m hm).2.2.trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hEnergy m hm i) (by positivity)) (sq_nonneg _)

end QG.Scalar.Measurements.Stations
