import QG.Scalar.Geometry.Flow.CutLimit
import Mathlib.Analysis.Normed.Module.Convex

/-! A uniform quadratic remainder for the physical gradient. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

def variationResidual (u y : Amp) : Amp :=
  G.grad u - G.grad y - G.linearization y (u - y)

theorem variationResidual_X (u y : Amp) : X 2 (G.variationResidual u y) :=
  x_sub (x_sub (G.grad_X u) (G.grad_X y)) (G.linearization_X y (u - y))

/-- Applying the Hamiltonian multiplier to the gradient remainder costs
two weights and keeps the quadratic bound in physical L². -/
theorem variation_residual_bound :
    ∃ r > 0, r ≤ G.radius ∧ ∃ K > 0, ∀ u y, inBall r u → inBall r y →
      normAmp (vectorField (G.variationResidual u y)) ≤
        K * ‖coordinates 2 u - coordinates 2 y‖ ^ 2 := by
  let P := physicalRiesz ∘ G.load
  let D := fderiv ℝ P
  have hAnalytic (p : Phase) (hp : p ∈ Metric.ball (0 : Phase) G.radius) : AnalyticAt ℝ P p :=
    (physicalRiesz.analyticAt _).comp (G.analytic p hp)
  have hD : ContDiffAt ℝ 1 D (0 : Phase) := (hAnalytic 0 (Metric.mem_ball_self G.positive)).fderiv.contDiffAt
  obtain ⟨L, s, hs, hLip⟩ := hD.exists_lipschitzOnWith
  obtain ⟨rL, hrL, hball⟩ := Metric.mem_nhds_iff.mp hs
  let r := min rL G.radius
  let A := Real.sqrt (Fintype.card Component)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  let K := A * (L : ℝ) + 1
  refine ⟨r, lt_min hrL G.positive, min_le_right _ _, K, by positivity, ?_⟩
  intro u y hu hy
  let p := coordinates 2 u
  let q := coordinates 2 y
  have hp : p ∈ Metric.ball (0 : Phase) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hu.1).trans_lt hu.2
  have hq : q ∈ Metric.ball (0 : Phase) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt hy.2
  have hin (z : Phase) (hz : z ∈ segment ℝ q p) : z ∈ Metric.ball (0 : Phase) r :=
    (convex_ball (0 : Phase) r).segment_subset hq hp hz
  have hs' (z : Phase) (hz : z ∈ Metric.ball (0 : Phase) r) : z ∈ s :=
    hball (Metric.ball_subset_ball (min_le_left _ _) hz)
  let F (z : Phase) := P z - D q z
  have hF (z : Phase) (hz : z ∈ segment ℝ q p) : HasFDerivAt F (D z - D q) z :=
    ((hAnalytic z (Metric.ball_subset_ball (min_le_right _ _) (hin z hz))).differentiableAt.hasFDerivAt).sub
      (D q).hasFDerivAt
  have hnorm (z : Phase) (hz : z ∈ segment ℝ q p) : ‖D z - D q‖ ≤ (L : ℝ) * ‖p - q‖ :=
    (lipschitzOnWith_iff_norm_sub_le.mp hLip (hs' z (hin z hz)) (hs' q hq)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) L.coe_nonneg)
  have hconv : Convex ℝ (segment ℝ q p) := convex_segment q p
  have hrem := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hF z hz).differentiableAt)
    (fun z hz => by rw [(hF z hz).fderiv]; exact hnorm z hz)
    (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)
  have he : coordinates 2 (G.variationResidual u y) = F p - F q := by
    have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
    rw [variationResidual, coordinates_sub (x_sub (G.grad_X u) (G.grad_X y)) (G.linearization_X _ _),
      coordinates_sub (G.grad_X u) (G.grad_X y), G.coordinates_linearization hyG,
      coordinates_sub hu.1 hy.1]
    simp only [grad, coordinates_loadAmplitude]
    change P p - P q - D q (p - q) = (P p - D q p) - (P q - D q q)
    rw [map_sub]
    abel
  calc
    _ ≤ xNorm 2 (G.variationResidual u y) := (vectorField_amplitude_bound (G.variationResidual_X u y)).2
    _ ≤ A * ‖coordinates 2 (G.variationResidual u y)‖ := xNorm_le_coordinates (G.variationResidual_X u y)
    _ = A * ‖F p - F q‖ := by rw [he]
    _ ≤ A * (((L : ℝ) * ‖p - q‖) * ‖p - q‖) := mul_le_mul_of_nonneg_left hrem hA
    _ = (A * (L : ℝ)) * ‖p - q‖ ^ 2 := by ring
    _ ≤ K * ‖p - q‖ ^ 2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
