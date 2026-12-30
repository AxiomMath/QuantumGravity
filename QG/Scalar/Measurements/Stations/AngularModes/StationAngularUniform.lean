import QG.Scalar.Measurements.NullFaces.Flux.FaceReadSupport

/-! Uniform solid harmonic coefficients of bounded oscillatory families. -/

noncomputable section

open MeasureTheory QG.ScalarModel Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private solidCoefficient_norm_le from QG.Scalar.Measurements.NullFaces.Flux.FaceReadSupport

set_option autoImplicit false

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

/-- A smooth amplitude on a compact set of parameters gives uniformly bounded solid
harmonic coefficients, for every real phase scale and shift. -/
theorem stationAngularUniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsCompact U) {A f : E → Function3}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ U, ∀ (R θ : ℝ) (i : QG.Scalar.Laboratory.SolidHarmonicIndex),
      |QG.Scalar.Laboratory.solidCoefficient (fun x => A a x * Real.cos (R * f a x + θ)) i| ≤ C := by
  let K := U ×ˢ Metric.sphere (0 : Space3) 1
  obtain ⟨M, hM⟩ := (hU.prod (isCompact_sphere (0 : Space3) 1)).bddAbove_image
    hA.continuous.norm.continuousOn
  let B := max 0 M
  have hB : 0 ≤ B := le_max_left _ _
  let T : C(Angle, ℝ) →L[ℝ] Lp ℝ 2 solid := ContinuousMap.toLp 2 solid ℝ
  refine ⟨‖T‖ * B, mul_nonneg (norm_nonneg T) hB, ?_⟩
  intro a ha R θ i
  have hAs : Continuous (A a) := hA.continuous.comp (continuous_const.prodMk continuous_id)
  have hFs : Continuous (f a) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hWave : Continuous (fun x => A a x * Real.cos (R * f a x + θ)) :=
    hAs.mul (Real.continuous_cos.comp ((hFs.const_mul R).add_const θ))
  have hBound (n : Angle) : ‖A a n.val * Real.cos (R * f a n.val + θ)‖ ≤ B := by
    have hk : (a, n.val) ∈ K := ⟨ha, n.property⟩
    have hAmp : ‖A a n.val‖ ≤ B :=
      (hM (mem_image_of_mem (fun q : E × Space3 => ‖A q.1 q.2‖) hk)).trans (le_max_right _ _)
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans hAmp
  rw [← Real.norm_eq_abs]
  exact solidCoefficient_norm_le hWave hB hBound i

end QG.Scalar.Measurements.Stations
