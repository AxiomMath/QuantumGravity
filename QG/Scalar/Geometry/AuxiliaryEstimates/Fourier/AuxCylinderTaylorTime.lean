import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTaylorSmooth

/-! Uniform time-coefficient derivative bounds for the analytic source
substitutions used in the cylindrical energy. -/

noncomputable section
open Filter Metric QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
set_option maxHeartbeats 1000000

/-- On a fixed weighted source ball, the time derivative of the normalized
cylindrical coefficient costs at most a constant times the weighted source
rate. The ball and the constant depend only on the Taylor series and the
source order. -/
theorem exists_cylinderTaylorCoefficient_timeDerivative_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hrP : (r : ℝ≥0∞) < P.radius) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (a : ℝ → ι → HarmonicLp 1) (t : ℝ) (v : ι → HarmonicLp 1),
        ‖a t‖ < δ → HasDerivAt a v t →
        ∃ dm : CylinderL1, HasDerivAt (fun τ =>
          normalizedCylinderCoefficient s ((sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum (a τ)))
          dm t ∧ ‖dm‖ ≤ K * ‖v‖ := by
  let F (a : ι → HarmonicLp 1) :=
    normalizedCylinderCoefficient s ((sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum a)
  let cost (a : ι → HarmonicLp 1) :=
    normalizedProductConstant s * ((Fintype.card ι : ℝ≥0∞) * ‖a‖ₑ)
  have hcost : Continuous cost := by
    apply (ENNReal.continuous_const_mul _).comp ((ENNReal.continuous_const_mul (by simp)).comp continuous_enorm)
    unfold normalizedProductConstant
    exact ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top
  have hzero : cost 0 < (r : ℝ≥0∞) := by simpa [cost] using hr
  have hsmooth (a : ι → HarmonicLp 1) (ha : cost a < (r : ℝ≥0∞)) :
      ContDiffAt ℝ 1 F a := by
    have h := (sourceTaylorSum_smooth_and_density s P a hr hrP ha).1
    exact ((normalizedCylinderCoefficient s).restrictScalars ℝ).contDiff.contDiffAt.comp a
      (h.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  let K := ‖fderiv ℝ F 0‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hD := ((hsmooth 0 hzero).continuousAt_fderiv one_ne_zero).norm
  have hK₀ : ‖fderiv ℝ F 0‖ < K := by simp [K]
  have hnear : ∀ᶠ a : ι → HarmonicLp 1 in 𝓝 0,
      cost a < (r : ℝ≥0∞) ∧ ‖fderiv ℝ F a‖ < K :=
    (hcost.continuousAt.eventually (gt_mem_nhds hzero)).and (hD.eventually (gt_mem_nhds hK₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, K, hδ, hK, fun a t v ha hv => ?_⟩
  obtain ⟨hfit, hbound⟩ := hball (show a t ∈ ball 0 δ by simpa [mem_ball, dist_zero_right] using ha)
  have hfd := ((hsmooth (a t) hfit).differentiableAt (by decide : (1 : ℕ∞ω) ≠ 0)).hasFDerivAt
  exact ⟨fderiv ℝ F (a t) v, hfd.comp_hasDerivAt t hv,
    ((fderiv ℝ F (a t)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
