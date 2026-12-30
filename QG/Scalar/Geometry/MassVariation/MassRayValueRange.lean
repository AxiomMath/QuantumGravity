import QG.Scalar.Geometry.Dirichlet.PerturbContinuity
import Mathlib.Analysis.Calculus.MeanValue

/-! A compact coefficient range near a bounded ray centre with a positive determinant floor. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet

/-- Uniform spatial convergence of the value coordinates to the centre
carries its determinant floor to one signed interval and gives a compact
range for the coefficient inputs. -/
theorem massRay_compact_value_range {X : Type*} (H : ℝ → X → ValueCoordinates)
    {R m : ℝ} (hm : 0 < m) (hb : ∀ x, ‖H 0 x‖ ≤ R)
    (hdet : ∀ x, m ≤ (DensityValues.ofCoords (H 0 x)).metric.det)
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 0, ∀ x, ‖H t x - H 0 x‖ < ε) :
    ∃ r > (0 : ℝ), ∃ K : Set ValueCoordinates, IsCompact K ∧
      (∀ z ∈ K, m/2 ≤ (DensityValues.ofCoords z).metric.det) ∧
      ∀ t ∈ Metric.ball 0 r, ∀ x, H t x ∈ K := by
  let D := fun z : ValueCoordinates => (DensityValues.ofCoords z).metric.det
  let S := Metric.closedBall (0 : ValueCoordinates) (R + 1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hDc : Continuous D := valueCoord_det_continuous
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hDc.continuousOn) (m/2) (half_pos hm)
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhds_iff.mp (hclose (min 1 δ) (lt_min zero_lt_one hδ))
  let K := S ∩ {z | m/2 ≤ D z}
  refine ⟨r, hr, K, hS.inter_right (isClosed_le continuous_const hDc), fun _ hz => hz.2,
    fun t htx x => ?_⟩
  have hc := ht htx x
  have htxS : H t x ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖H t x‖ = ‖(H t x - H 0 x) + H 0 x‖ := by rw [sub_add_cancel]
      _ ≤ ‖H t x - H 0 x‖ + ‖H 0 x‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add (hc.le.trans (min_le_left _ _)) (hb x)
      _ = R + 1 := add_comm ..
  have hxS : H 0 x ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hb x).trans (le_add_of_nonneg_right zero_le_one)
  have hdiff := hd (H t x) htxS (H 0 x) hxS
    (by simpa only [dist_eq_norm] using hc.trans_le (min_le_right 1 δ))
  rw [Real.dist_eq, abs_lt] at hdiff
  refine ⟨htxS, ?_⟩
  change m/2 ≤ D (H t x)
  have hd₀ : m ≤ D (H 0 x) := hdet x
  linarith [hd₀, hdiff.1]

/-- A uniform norm bound on the first value jet gives the compact
coefficient range on a smaller signed interval. -/
theorem massRay_compact_value_range_of_deriv {X : Type*} (H : ℝ → X → ValueCoordinates)
    {ρ R m D : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hD : 0 ≤ D)
    (hb : ∀ x, ‖H 0 x‖ ≤ R)
    (hdet : ∀ x, m ≤ (DensityValues.ofCoords (H 0 x)).metric.det)
    (hf : ∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ x, DifferentiableAt ℝ (H · x) t)
    (hd : ∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ x, ‖deriv (H · x) t‖ ≤ D) :
    ∃ r > (0 : ℝ), ∃ K : Set ValueCoordinates, IsCompact K ∧
      (∀ z ∈ K, m/2 ≤ (DensityValues.ofCoords z).metric.det) ∧
      ∀ t ∈ Metric.ball 0 r, ∀ x, H t x ∈ K := by
  apply massRay_compact_value_range H hm hb hdet
  intro ε hε
  let r := min ρ (ε / (D + 1))
  have hD₁ : 0 < D + 1 := by linarith
  have hr : 0 < r := lt_min hρ (div_pos hε hD₁)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht x
  have ht' := Metric.ball_subset_ball (min_le_left ρ (ε / (D+1))) ht
  have hzero : (0 : ℝ) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have hle := (convex_ball (0 : ℝ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => hf s hs x) (fun s hs => hd s hs x) hzero ht'
  have hsmall : ‖t‖ < ε / (D+1) := by
    have ht₀ := Metric.ball_subset_ball (min_le_right ρ (ε / (D+1))) ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht₀
  rw [sub_zero] at hle
  refine hle.trans_lt ?_
  have huv := (lt_div_iff₀ hD₁).1 hsmall
  nlinarith [norm_nonneg t]


end QG.Scalar.Geometry.Dirichlet
