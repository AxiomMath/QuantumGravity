import QG.Scalar.Measurements.NullFaces.Flux.StationProbeReading

/-! Linearity of the station Wronskian for profiles with local C¹ representatives. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationProbeWronskian_congr
  from QG.Scalar.Measurements.NullFaces.Flux.StationProbeReading

set_option autoImplicit false

theorem stationSpherical_wronskian {α : Type} [Fintype α] {d : ℝ} (hd : 0 < d)
    (a : α → ℝ) (f : α → ℝ → ℝ) (g v : ℝ → ℝ)
    (hf : ∀ i, ∃ F : ℝ → ℝ, (∀ t ∈ Icc 0 d, ContDiffAt ℝ 1 F t) ∧ EqOn (f i) F (Ioo 0 d))
    (hv : ContDiff ℝ ∞ v)
    (h : ∀ s ∈ Ioo 0 d, g s = ∑ i, a i * f i s) :
    (∫ s in (0:ℝ)..d, v s * deriv g s - deriv v s * g s) =
      ∑ i, a i * ∫ s in (0:ℝ)..d, v s * deriv (f i) s - deriv v s * f i s := by
  choose F hF hEq using hf
  let G (t : ℝ) := ∑ i, a i * F i t
  let W (u : ℝ → ℝ) (t : ℝ) := v t * deriv u t - deriv v t * u t
  have hG : EqOn g G (Ioo 0 d) := by
    intro t ht
    exact (h t ht).trans (Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (hEq i ht))
  have hIntegrable (i : α) : IntervalIntegrable (fun t => a i * W (F i) t) volume 0 d := by
    apply ContinuousOn.intervalIntegrable_of_Icc hd.le
    apply continuousOn_const.mul
    apply ContinuousOn.sub
    · exact hv.continuous.continuousOn.mul fun t ht =>
        ((hF i t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    · exact (hv.continuous_deriv (by simp)).continuousOn.mul fun t ht =>
        (hF i t ht).continuousAt.continuousWithinAt
  change (∫ t in (0:ℝ)..d, W g t) = ∑ i, a i * ∫ t in (0:ℝ)..d, W (f i) t
  calc
    _ = ∫ t in (0:ℝ)..d, W G t := stationProbeWronskian_congr hd.le hG v
    _ = ∫ t in (0:ℝ)..d, ∑ i, a i * W (F i) t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hd.le
      intro t ht
      have hDeriv : HasDerivAt G (∑ i, a i * deriv (F i) t) t :=
        HasDerivAt.fun_sum fun i _ =>
          ((hF i t (Ioo_subset_Icc_self ht)).differentiableAt_one.hasDerivAt).const_mul (a i)
      simp only [W, hDeriv.deriv, G, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, a i * ∫ t in (0:ℝ)..d, W (F i) t := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hIntegrable i)]
      simp only [intervalIntegral.integral_const_mul]
    _ = _ := Finset.sum_congr rfl fun i _ =>
      congrArg (a i * ·) (stationProbeWronskian_congr hd.le (hEq i) v).symm

end QG.Scalar.Measurements.Stations
