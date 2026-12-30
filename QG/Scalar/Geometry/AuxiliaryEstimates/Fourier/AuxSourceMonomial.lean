import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceProduct
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Continuous multilinear lifts of the positive-degree mode monomials. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 1100000

private def prependProductLinear {n : ℕ} (s : ℕ)
    (M : (HarmonicLp 1) [×n]→L[ℂ] HarmonicLp 1) :
    HarmonicLp 1 →ₗ[ℂ] ((HarmonicLp 1) [×n]→L[ℂ] HarmonicLp 1) where
  toFun f := (sourceProductCLM s f).compContinuousMultilinearMap M
  map_add' f g := by
    apply ContinuousMultilinearMap.ext
    intro u
    change sourceProductCLM s (f + g) (M u) = sourceProductCLM s f (M u) + sourceProductCLM s g (M u)
    simp only [map_add, add_apply]
  map_smul' a f := by
    apply ContinuousMultilinearMap.ext
    intro u
    change sourceProductCLM s (a • f) (M u) = a • sourceProductCLM s f (M u)
    simp only [map_smul, smul_apply]

private theorem prependProduct_norm {n : ℕ} (s : ℕ)
    (M : (HarmonicLp 1) [×n]→L[ℂ] HarmonicLp 1) (f : HarmonicLp 1) :
    ‖prependProductLinear s M f‖ ≤ ((normalizedProductConstant s).toReal * ‖M‖) * ‖f‖ := by
  change ‖(sourceProductCLM s f).compContinuousMultilinearMap M‖ ≤ _
  calc
    _ ≤ ‖sourceProductCLM s f‖ * ‖M‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ (‖sourceProductCLM s‖ * ‖f‖) * ‖M‖ := by gcongr; exact (sourceProductCLM s).le_opNorm f
    _ ≤ ((normalizedProductConstant s).toReal * ‖f‖) * ‖M‖ := by gcongr; exact norm_sourceProductCLM_le s
    _ = _ := by ring

private def prependProduct {n : ℕ} (s : ℕ)
    (M : (HarmonicLp 1) [×n]→L[ℂ] HarmonicLp 1) : (HarmonicLp 1) [×(n+1)]→L[ℂ] HarmonicLp 1 :=
  ((prependProductLinear s M).mkContinuous _ (prependProduct_norm s M)).uncurryLeft

private theorem prependProduct_apply {n : ℕ} (s : ℕ)
    (M : (HarmonicLp 1) [×n]→L[ℂ] HarmonicLp 1) (f : Fin (n + 1) → HarmonicLp 1) :
    prependProduct s M f = sourceProductCLM s (f 0) (M fun i => f i.succ) := rfl

private theorem norm_prependProduct_le {n : ℕ} (s : ℕ)
    (M : (HarmonicLp 1) [×n]→L[ℂ] HarmonicLp 1) :
    ‖prependProduct s M‖ ≤ (normalizedProductConstant s).toReal * ‖M‖ := by
  unfold prependProduct
  rw [ContinuousLinearMap.uncurryLeft_norm]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The `n+1`-factor normalized Fourier monomial is continuous multilinear
on the weighted harmonic L¹ source space. -/
def sourceMonomial (s : ℕ) : (n : ℕ) → (HarmonicLp 1) [×(n+1)]→L[ℂ] HarmonicLp 1
  | 0 => (continuousMultilinearCurryFin1 ℂ (HarmonicLp 1) (HarmonicLp 1)).symm
      (ContinuousLinearMap.id ℂ (HarmonicLp 1))
  | n + 1 => prependProduct s (sourceMonomial s n)

theorem norm_sourceMonomial_le (s n : ℕ) :
    ‖sourceMonomial s n‖ ≤ (normalizedProductConstant s).toReal ^ n := by
  induction n with
  | zero => simp [sourceMonomial, ContinuousLinearMap.norm_id_le]
  | succ n ih =>
    exact (norm_prependProduct_le s (sourceMonomial s n)).trans
      ((mul_le_mul_of_nonneg_left ih ENNReal.toReal_nonneg).trans_eq (pow_succ' _ _).symm)

theorem sourceDensity_sourceMonomial (s n : ℕ) (f : Fin (n + 1) → HarmonicLp 1) (l : ℤ) :
    sourceDensity s (sourceMonomial s n f) l =ᵐ[volume] modeMonomial n (fun i => sourceDensity s (f i)) l := by
  induction n generalizing l with
  | zero =>
    simp only [sourceMonomial, modeMonomial]
    exact EventuallyEq.rfl
  | succ n ih =>
    have he := sourceDensity_sourceProductCLM s (f 0) (sourceMonomial s n (fun i => f i.succ)) l
    have hmono (m : ℤ) := ih (fun i => f i.succ) m
    rw [sourceMonomial, prependProduct_apply]
    apply he.trans
    apply EventuallyEq.of_eq
    funext k
    unfold normalizedModeProduct modeMonomial
    congr 1
    unfold modeProduct
    apply tsum_congr
    intro m
    exact congrFun (convolution_congr (ContinuousLinearMap.mul ℝ ℂ)
      (EventuallyEq.rfl (f := sourceDensity s (f 0) m)) (hmono (l - m))) k

end QG.Scalar.Geometry.AuxiliaryPrice
