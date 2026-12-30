import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureOperator
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Finite-rank approximation of the compact driven aperture. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel.BH.Driven MeasureTheory Set
open scoped InnerProductSpace

variable {d : Mesh} {R : ℝ}

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

private def closedSpatialWindow (d : Mesh) (R : ℝ) : Set ℝ :=
  Icc (Lw d R / 2) (6 * Lw d R)

private def frequencyWindow (d : Mesh) (R : ℝ) : Set ℝ :=
  Icc (gap d R / 4) (3 * bandwidth R)

private def frequencyWindowOne (d : Mesh) (R : ℝ) : WaveL2 :=
  indicatorConstLp (s := frequencyWindow d R) 2 measurableSet_Icc isCompact_Icc.measure_ne_top 1

private theorem kernelLp_dist_bound (a : Aperture d R) {x y ε : ℝ}
    (hclose : ∀ k ∈ frequencyWindow d R, dist (apertureKernel a x k) (apertureKernel a y k) ≤ ε) :
    dist (kernelLp a x) (kernelLp a y) ≤ ε * ‖frequencyWindowOne d R‖ := by
  have hone : ⇑(frequencyWindowOne d R) =ᵐ[volume]
      (frequencyWindow d R).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  rw [dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (kernelLp a x) (kernelLp a y), kernelLp_ae a x,
    kernelLp_ae a y, hone] with k hsub hx hy h1
  rw [hsub]
  change ‖kernelLp a x k - kernelLp a y k‖ ≤ ε * ‖frequencyWindowOne d R k‖
  rw [hx, hy, h1]
  by_cases hk : k ∈ frequencyWindow d R
  · simpa only [dist_eq_norm, indicator_of_mem hk, norm_one, mul_one] using hclose k hk
  · have hzero (t : ℝ) : apertureKernel a t k = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hk (a.band.2.2.2 (apertureKernel_support a t hm))
    simp only [hzero, sub_zero, norm_zero, indicator_of_notMem hk, mul_zero, le_rfl]

private theorem kernelLp_continuousOn (a : Aperture d R) :
    ContinuousOn (kernelLp a) (closedSpatialWindow d R) := by
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  let ρ := ε / (‖frequencyWindowOne d R‖ + 1)
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hcompact : IsCompact (closedSpatialWindow d R ×ˢ frequencyWindow d R) :=
    isCompact_Icc.prod isCompact_Icc
  have hcontinuous := hcompact.uniformContinuousOn_of_continuous (apertureKernel_continuous a).continuousOn
  obtain ⟨δ, hδ, happ⟩ := Metric.uniformContinuousOn_iff.1 hcontinuous ρ hρ
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hbound : dist (kernelLp a x) (kernelLp a y) ≤ ρ * ‖frequencyWindowOne d R‖ := by
    apply kernelLp_dist_bound
    intro k hk
    exact (happ (x, k) ⟨hx, hk⟩ (y, k) ⟨hy, hk⟩
      (by simpa only [dist_prod_same_right] using hxy)).le
  calc
    _ ≤ ρ * ‖frequencyWindowOne d R‖ := hbound
    _ < ρ * (‖frequencyWindowOne d R‖ + 1) := by
      apply mul_lt_mul_of_pos_left _ hρ
      linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

private theorem apertureProjection_estimate (a : Aperture d R) (V : Submodule ℂ WaveL2)
    [V.HasOrthogonalProjection] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (happrox : ∀ x ∈ apertureSpatialWindow d R,
      ‖kernelLp a x - V.starProjection (kernelLp a x)‖ ≤ ρ) :
    ‖apertureSpatialRestriction a - (apertureSpatialRestriction a).comp V.starProjection‖
      ≤ ρ * ‖spatialWindowOne d R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound
    (apertureSpatialRestriction a - (apertureSpatialRestriction a).comp V.starProjection)
    (mul_nonneg hρ (norm_nonneg _)) ?_
  intro f
  change ‖apertureSpatialRestriction a f - apertureSpatialRestriction a (V.starProjection f)‖ ≤ _
  rw [mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (apertureSpatialRestriction a f)
    (apertureSpatialRestriction a (V.starProjection f)),
    apertureSpatialRestriction_apply_ae a f,
    apertureSpatialRestriction_apply_ae a (V.starProjection f),
    spatialWindowOne_ae d R] with x hsub hf hproj hone
  rw [hsub]
  change ‖apertureSpatialRestriction a f x - apertureSpatialRestriction a (V.starProjection f) x‖ ≤ _
  rw [hf, hproj, hone]
  by_cases hx : x ∈ apertureSpatialWindow d R
  · simp only [apertureSpatialWave, indicator_of_mem hx,
      Bplus_cut_eq_inner, norm_one, mul_one]
    rw [← V.inner_starProjection_left_eq_right, ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (happrox x hx) (norm_nonneg _))
  · simp only [apertureSpatialWave, indicator_of_notMem hx, sub_zero, norm_zero, mul_zero, le_rfl]

/-- The spatial restriction is the operator-norm limit of restrictions to
finite-dimensional spans of evaluation kernels. -/
theorem apertureSpatialRestriction_isCompactOperator (a : Aperture d R) :
    IsCompactOperator (apertureSpatialRestriction a) := by
  let A := apertureSpatialRestriction a
  let compactMaps : Set (WaveL2 →L[ℂ] WaveL2) := {T | IsCompactOperator T}
  have hclosed : IsClosed compactMaps := isClosed_setOfPred_isCompactOperator
  apply hclosed.closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  let ρ := ε / (‖spatialWindowOne d R‖ + 1)
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hcompact : IsCompact (kernelLp a '' closedSpatialWindow d R) :=
    isCompact_Icc.image_of_continuousOn (kernelLp_continuousOn a)
  obtain ⟨net, _, hnet, hcover⟩ := hcompact.finite_cover_balls hρ
  let V : Submodule ℂ WaveL2 := Submodule.span ℂ net
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hnet
  have happrox (x : ℝ) (hx : x ∈ apertureSpatialWindow d R) :
      ‖kernelLp a x - V.starProjection (kernelLp a x)‖ ≤ ρ := by
    have hx' : kernelLp a x ∈ kernelLp a '' closedSpatialWindow d R :=
      mem_image_of_mem _ (Ioc_subset_Icc_self hx)
    obtain ⟨v, hv, hdist⟩ := mem_iUnion₂.1 (hcover hx')
    rw [← dist_eq_norm, V.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hv)).trans (Metric.mem_ball.1 hdist).le
  let T := A.comp V.starProjection
  have hT : T ∈ compactMaps := by
    have hP : IsCompactOperator V.orthogonalProjectionOnto := isCompactOperator_of_locallyCompactSpace_dom _
    exact hP.clm_comp (A.comp V.subtypeL)
  refine ⟨T, hT, ?_⟩
  rw [dist_eq_norm]
  calc
    _ ≤ ρ * ‖spatialWindowOne d R‖ := apertureProjection_estimate a V hρ.le happrox
    _ < ρ * (‖spatialWindowOne d R‖ + 1) := by
      apply mul_lt_mul_of_pos_left _ hρ
      linarith
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- The adjoint-square aperture is compact. -/
theorem apertureOperator_isCompactOperator (a : Aperture d R) :
    IsCompactOperator (apertureOperator a) :=
  (apertureSpatialRestriction_isCompactOperator a).clm_comp (apertureSpatialRestriction a).adjoint

end QG.Scalar.Records
