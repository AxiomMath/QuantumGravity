import QG.Scalar.Measurements.Stations.Variation.StationChangePosition
import QG.Scalar.Geometry.Dirichlet.CandidateRay
import QG.Scalar.Measurements.Area.Focusing.AngularGreen

/-! The local squared norm of the free part of the metric rate at a change of station. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel
open private polar_ball from QG.Scalar.Measurements.Area.Focusing.AngularGreen

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The free summand of `Geometry.Dirichlet.candidateRayMetricRate` for a label. -/
def stationChangeMetric (c : Constants) (w : Label) : Metric3 :=
  fun x => Matrix.of fun i j => c.kappa * (Canonical.Energy.data (energyData c w)).q i j x

theorem stationChange_metric (c : Constants) {b : ℝ} (hb : 0 < b) :
    ∃ L > (0:ℝ), ∀ w : Label, let h := stationChangeMetric c w
      (∀ i j, Continuous (fun x => h x i j)) ∧
      (∫ r in Set.Ioo 0 b, r^2 * ∫ n : Angle, dot3 (h (r • n.val)) (h (r • n.val)) ∂solid) ≤
        L * normAmp (amplitude c.hbar w)^2 := by
  obtain ⟨K, hK, hpos⟩ := stationChange_position c hb
  refine ⟨1 + 9 * c.kappa ^ 2 * K, by positivity, ?_⟩
  intro w h
  let A := normAmp (amplitude c.hbar w)
  let B := Metric.ball (0 : Space3) b
  have hy := QG.Canonical.CarrierLabels.smoothLabels c w
  have hc (i j : Axis) : Continuous (fun x => h x i j) :=
    continuous_const.mul (QG.Canonical.Energy.position_smooth hy (tt i j)).continuous
  have he : (fun x => dot3 (h x) (h x)) = fun x => ∑ i : Axis, ∑ j : Axis, (h x i j)^2 := by
    funext x
    simp only [dot3, pow_two]
  have hcont : Continuous (fun x => dot3 (h x) (h x)) := by
    rw [he]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hc i j).pow 2
  have hpolar := polar_ball hcont hb
  rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo] at hpolar
  refine ⟨hc, ?_⟩
  rw [← hpolar, he]
  have hi (i j : Axis) : IntegrableOn (fun x => (h x i j)^2) B :=
    ((hc i j).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 b)
      |>.mono_set Metric.ball_subset_closedBall
  have hbound (i j : Axis) :
      (∫ x in B, (h x i j)^2) ≤ c.kappa ^ 2 * (K * A ^ 2) := by
    change (∫ x in B, (c.kappa * position (energyData c w) (tt i j) x)^2) ≤ _
    simp_rw [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hpos w (tt i j)) (sq_nonneg _)
  change (∫ x in B, ∑ i : Axis, ∑ j : Axis, (h x i j)^2) ≤ _ * A ^ 2
  calc
    _ = ∑ i : Axis, ∑ j : Axis, ∫ x in B, (h x i j)^2 := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
    _ ≤ ∑ i : Axis, ∑ j : Axis, c.kappa ^ 2 * (K * A ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j
    _ = 9 * c.kappa ^ 2 * K * A ^ 2 := by
      norm_num [Axis, nsmul_eq_mul]
      ring
    _ ≤ (1 + 9 * c.kappa ^ 2 * K) * A ^ 2 := by
      nlinarith only [sq_nonneg A]

end QG.Scalar.Measurements.Stations
