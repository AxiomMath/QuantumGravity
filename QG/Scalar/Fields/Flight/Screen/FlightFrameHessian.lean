import QG.Scalar.Geometry.Dirichlet.VariationEstimate
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! Both the strong and unweighted prices of the Hessian on the same
compact set of backgrounds. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

open private norm_congr from QG.Scalar.Geometry.Flow.Composition

theorem flight_frame_hessian {c : Constants} (F : EinsteinFlow c)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    {z : (ℝ × ℝ) × ℝ → Amp}
    (hBall : ∀ q ∈ K, inBall F.gradient.radius (z q))
    (hZ : ContinuousOn (coordinates 2 ∘ z) K) :
    ∃ J ≥ (1:ℝ), ∀ q ∈ K,
    (∀ w, X 2 w → X 2 (F.gradient.linearization (z q) w) ∧
      xNorm 2 (F.gradient.linearization (z q) w) ≤ J * xNorm 2 w) ∧
    ∀ {u v : Amp}, X 2 u → X 2 v →
      normAmp (F.gradient.linearization (z q) u - F.gradient.linearization (z q) v) ≤
        J * normAmp (u - v) := by

  let G := F.gradient
  let D := fderiv ℝ (physicalRiesz ∘ G.load)
  have hD : ContinuousOn D (Metric.ball (0 : Phase) G.radius) := by
    intro p hp
    have hAnalytic := (physicalRiesz.analyticAt (G.load p)).comp (G.analytic p hp)
    exact hAnalytic.fderiv.continuousAt.continuousWithinAt
  have hMaps : MapsTo (coordinates 2 ∘ z) K (Metric.ball (0 : Phase) G.radius) :=
    fun q hq => G.coordinates_mem (hBall q hq)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hD.comp hZ hMaps)
  let J := max 1 C
  have hJ : 1 ≤ J := le_max_left _ _
  let H := Real.sqrt (Fintype.card Component)
  refine ⟨max J (H*J), hJ.trans (le_max_left ..), ?_⟩
  intro q hq
  have hy : inBall G.radius (z q) := hBall q hq
  have hOp : ‖D (coordinates 2 (z q))‖ ≤ J := (hC q hq).trans (le_max_right _ _)
  have hBound (w : Amp) : ‖coordinates 2 (G.linearization (z q) w)‖ ≤ J * ‖coordinates 2 w‖ := by
    rw [G.coordinates_linearization hy w]
    exact ((D (coordinates 2 (z q))).le_opNorm (coordinates 2 w)).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  constructor
  · intro w hw
    have hT := G.linearization_X (z q) w
    refine ⟨hT,(xNorm_le_coordinates hT).trans ?_⟩
    have he := (hBound w).trans (mul_le_mul_of_nonneg_left (coordinates_norm_le_xNorm hw)
      (zero_le_one.trans hJ))
    refine (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)
  intro u v hu hv
  rw [← norm_congr (G.linearization_sub_ae hy hu hv)]
  refine (symmetric_X2_bound (G.linearization (z q)) (zero_le_one.trans hJ)
    (fun w _ => ⟨G.linearization_X _ _, hBound w⟩) (fun _ _ hw hw' => G.symmetric hy hw hw')
    _ (x_sub hu hv)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
