import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxPhysicalLp
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGalerkin
import Mathlib.Analysis.Fourier.AddCircle

/-! Physical Plancherel for the angularly truncated carrier, using
normalized circle measure and the original spatial Lebesgue measure. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

open private scaledMode_memLp_two from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxPhysicalLp

private local instance carrierCirclePeriod_pos : Fact (0 < (2 * Real.pi : ℝ)) :=
  ⟨by positivity⟩

/-- The physical angular variable in the envelope has period 2π. -/
abbrev CarrierPhase := AddCircle (2 * Real.pi)

/-- Unit circle mass matches counting measure of Fourier coefficients. -/
abbrev carrierPhaseProbability : Measure CarrierPhase := AddCircle.haarAddCircle

/-- Fourier synthesis in phase with a fixed finite mode set. -/
theorem integral_carrierPhase_norm_sq_sum (J : Finset ℤ) (a : ℤ → ℂ) :
    ∫ θ : CarrierPhase, ‖∑ l ∈ J, a l * fourier l θ‖ ^ 2 ∂carrierPhaseProbability =
      ∑ l ∈ J, ‖a l‖ ^ 2 := by
  classical
  let F : C(CarrierPhase, ℂ) := ∑ l ∈ J, a l • fourier l
  let T := ContinuousMap.toLp (E := ℂ) 2 carrierPhaseProbability ℂ
  have hF (θ : CarrierPhase) : F θ = ∑ l ∈ J, a l * fourier l θ := by
    simp only [F, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hsum : T F = ∑ l ∈ J, a l • (fourierLp 2 l : Lp ℂ 2 carrierPhaseProbability) := by
    simp only [T, F, map_sum, map_smul]
  have hnorm : ‖T F‖ ^ 2 = ∫ θ : CarrierPhase, ‖F θ‖ ^ 2 ∂carrierPhaseProbability := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ContinuousMap.inner_toLp]
    rw [show (fun θ : CarrierPhase => F θ * (starRingEnd ℂ) (F θ)) =
      (fun θ => ((‖F θ‖ ^ 2 : ℝ) : ℂ)) from funext fun θ => by
        rw [Complex.mul_conj, Complex.sq_norm]]
    change (∫ θ : CarrierPhase, ((‖F θ‖ ^ 2 : ℝ) : ℂ) ∂carrierPhaseProbability).re = _
    rw [integral_complex_ofReal]
    simp
  rw [← show (∫ θ : CarrierPhase, ‖F θ‖ ^ 2 ∂carrierPhaseProbability) = _ from
    integral_congr_ae (Eventually.of_forall fun θ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hF θ)), ← hnorm, hsum,
    norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum]
  have hOrth := orthonormal_iff_ite.mp (@orthonormal_fourier (2*Real.pi) _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [sum_inner]
  simp only [inner_smul_left, inner_smul_right, hOrth, map_sum]
  rw [Finset.sum_eq_single l]
  · simp [Complex.mul_conj, Complex.sq_norm]
  · intro j hj hne
    simp [hne]
  · exact fun h => (h hl).elim

/-- Physical finite-angular reconstruction in unmodulated cylinder
coordinates. Spatial inverse transforms retain the unitary normalization. -/
def carrierPhaseReadout (J : Finset ℤ) (f : ModeDensity) (θ : CarrierPhase) (x : Space3) : ℂ :=
  ∑ l ∈ J, ((auxFourierNormalization : ℂ) * auxFourierMode 0 f 0 x l) * fourier l θ

/-- Exact Plancherel identity in the product coordinates of the envelope. -/
theorem integral_carrierPhaseReadout_norm_sq (J : Finset ℤ) (f : ModeDensity)
    (h₁ : ∀ l ∈ J, Integrable (f l)) (h₂ : ∀ l ∈ J, MemLp (f l) 2 volume) :
    (∫ x : Space3, ∫ θ : CarrierPhase, ‖carrierPhaseReadout J f θ x‖ ^ 2 ∂carrierPhaseProbability) =
      ∑ l ∈ J, ∫ k : Space3, ‖f l k‖ ^ 2 := by
  let F (l : ℤ) (x : Space3) := (auxFourierNormalization : ℂ) * auxFourierMode 0 f 0 x l
  have hPhase (x : Space3) :
      (∫ θ : CarrierPhase, ‖carrierPhaseReadout J f θ x‖ ^ 2 ∂carrierPhaseProbability) =
        ∑ l ∈ J, ‖F l x‖ ^ 2 := integral_carrierPhase_norm_sq_sum J (fun l => F l x)
  have hP (l : ℤ) (h : l ∈ J) := scaledMode_memLp_two 0 0 l (h₁ l h) (h₂ l h)
  simp_rw [hPhase]
  rw [integral_finsetSum _ fun l hl =>
    (memLp_two_iff_integrable_sq_norm (hP l hl).1.aestronglyMeasurable).mp (hP l hl).1]
  apply Finset.sum_congr rfl
  intro l hl
  have hf (g : Space3 → ℂ) (h : MemLp g 2 volume) :
      ‖(h.toLp g : Lp ℂ 2 volume)‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
    rw [Lp.norm_toLp]
    change lpNorm g 2 volume ^ 2 = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      h.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rw [← hf _ (hP l hl).1, ← hf _ (h₂ l hl), Lp.norm_toLp, Lp.norm_toLp, (hP l hl).2]

end QG.Scalar.Geometry.AuxiliaryPrice
