import QG.Scalar.Measurements.Stations.Pulses.StationPortNorm
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Synthesis bounds and skew pairing constraints in normalized station coordinates. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open private stationSkew_transpose from QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates

set_option autoImplicit false

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {α β : Type} [Fintype α] [Fintype β]

theorem stationMomentCoordinates (f : AxisIndex α → Amp)
    (h : ∀ b : AxisIndex α → ℝ, 2 * normAmp (∑ i, b i • f i)^2 = ∑ i, (b i)^2)
    (g : AxisIndex β → Amp) (A : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (ha : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i) {B : ℝ}
    (hb : 0 ≤ B) (hg : stationSynthesisBound g B) :
    (∀ b : AxisIndex β → ℝ, (∑ j, b j • g j) =ᵐ[volume] ∑ i, (A *ᵥ b) i • f i) ∧
    ‖A‖ ≤ Real.sqrt 2 * B := by
  have hs (b : AxisIndex β → ℝ) :
      (∑ j, b j • g j) =ᵐ[volume] ∑ i, (A *ᵥ b) i • f i := by
    have hsum : (∑ j, b j • (∑ i, A i j • f i)) = ∑ i, (A *ᵥ b) i • f i := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    rw [← hsum]
    filter_upwards [ae_all_iff.mpr ha] with x hx
    simp only [Finset.sum_apply, Pi.smul_apply, hx]
  refine ⟨hs, ?_⟩
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hb) ?_
  intro x
  let b : AxisIndex β → ℝ := x
  let y : EuclideanSpace ℝ (AxisIndex α) := WithLp.toLp 2 (A *ᵥ b)
  change ‖y‖ ≤ Real.sqrt 2 * B * ‖x‖
  have hnorm : normAmp (∑ j, b j • g j) = normAmp (∑ i, (A *ᵥ b) i • f i) := by
    unfold normAmp
    rw [realFrame_pair_congr (hs b) (hs b)]
  have hy : ‖y‖ ^ 2 = 2 * normAmp (∑ j, b j • g j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, hnorm]
    exact (h (A *ᵥ b)).symm
  have hx : Real.sqrt (∑ j, (b j)^2) = ‖x‖ := by
    rw [← EuclideanSpace.real_norm_sq_eq x, Real.sqrt_sq (norm_nonneg _)]
  have hnonneg : 0 ≤ normAmp (∑ j, b j • g j) := Real.sqrt_nonneg _
  calc
    ‖y‖ = Real.sqrt 2 * normAmp (∑ j, b j • g j) := by
      rw [← Real.sqrt_sq (norm_nonneg y), hy, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq hnonneg]
    _ ≤ Real.sqrt 2 * B * ‖x‖ := by
      rw [mul_assoc, ← hx]
      exact mul_le_mul_of_nonneg_left (hg b) (Real.sqrt_nonneg _)

omit [Fintype β] in
private theorem stationMomentSkew_inCoordinates {f : AxisIndex α → Amp}
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    {u v : AxisIndex β → Amp} (hu : ∀ i, Amplitude (u i))
    (D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hd : ∀ j, u j =ᵐ[volume] ∑ i, D i j • f i)
    (he : ∀ j, v j =ᵐ[volume] ∑ i, E i j • f i) :
    stationSkew u v = D.transpose * symplecticMatrix α * E := by
  have hfValid := stationAxis_valid hf
  have hLeft := congrArg Matrix.transpose (stationPair_mul hfValid hfValid D hd).2
  rw [Matrix.transpose_mul, stationSkew_transpose, stationSkew_transpose, Matrix.mul_neg,
    neg_inj, stationSkew_canonical hf] at hLeft
  rw [← (stationPair_mul hfValid hu E he).2, ← hLeft]

theorem stationMomentCoordinates_jets (f : AxisIndex α → Amp)
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (g u v : AxisIndex β → Amp) (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (hu : ∀ i, Amplitude (u i)) (hv : ∀ i, Amplitude (v i))
    (A D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (ha : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i)
    (hd : ∀ j, u j =ᵐ[volume] ∑ i, D i j • f i)
    (he : ∀ j, v j =ᵐ[volume] ∑ i, E i j • f i)
    (h₁ : stationSkew g u + stationSkew u g = 0)
    (h₂ : stationSkew g v + stationSkew v g + stationSkew u u = 0) :
    symplecticAdjoint A * D + symplecticAdjoint D * A = 0 ∧
    symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D * D = 0 := by
  have hgValid := stationAxis_valid hg
  rw [stationMomentSkew_inCoordinates hf hgValid A D ha hd,
    stationMomentSkew_inCoordinates hf hu D A hd ha] at h₁
  rw [stationMomentSkew_inCoordinates hf hgValid A E ha he,
    stationMomentSkew_inCoordinates hf hv E A he ha,
    stationMomentSkew_inCoordinates hf hu D D hd hd] at h₂
  constructor
  · simpa only [Matrix.mul_add, Matrix.mul_zero, symplecticAdjoint, Matrix.mul_assoc] using
      congrArg (fun M => -symplecticMatrix β * M) h₁
  · simpa only [Matrix.mul_add, Matrix.mul_zero, symplecticAdjoint, Matrix.mul_assoc] using
      congrArg (fun M => -symplecticMatrix β * M) h₂

end QG.Scalar.Measurements.Stations
