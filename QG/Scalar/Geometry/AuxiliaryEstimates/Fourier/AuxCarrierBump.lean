import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierInversion
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowCut
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The actual compact spatial multiplier for buffered cylindrical evolution. -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem period_pos : 0 < 2 * Real.pi := by positivity

private def bumpSchwartz {p : Space3} (β : ContDiffBump p) : SchwartzMap Space3 ℂ :=
  (β.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp β.contDiff)

private def fourierScale : Space3 ≃L[ℝ] Space3 :=
  (LinearEquiv.smulOfNeZero ℝ Space3 (2 * Real.pi)⁻¹
    (inv_ne_zero period_pos.ne')).toContinuousLinearEquiv

/-- The Fourier kernel of the fixed physical bump, in the unitary spatial convention. -/
def carrierBumpFourier {p : Space3} (β : ContDiffBump p) : SchwartzMap Space3 ℂ :=
  (auxFourierNormalization : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ fourierScale (𝓕 (bumpSchwartz β))

theorem spatialCutMode_norm (s : ℕ) (q : ℝ≥0∞) (χ : Space3 → ℂ) :
    modeSourceNorm s q (spatialCutMode χ) =
      eLpNorm (weightedMode s (spatialCutMode χ) 0) q volume := by
  unfold modeSourceNorm
  rw [tsum_eq_single 0]
  intro l hl
  have he : weightedMode s (spatialCutMode χ) l = 0 := by
    funext k
    simp [weightedMode, spatialCutMode, hl]
  rw [he, eLpNorm_zero]

theorem carrierBumpFourier_weighted_memLp {p : Space3} (β : ContDiffBump p)
    (s : ℕ) (q : ℝ≥0∞) : MemLp (weightedMode s (spatialCutMode (carrierBumpFourier β)) 0)
      q volume := by
  let w : Space3 → ℝ := fun k => (1 + ‖k‖ ^ 2) ^ s
  have hw : w.HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (1 : ℝ)).add
      (Function.hasTemperateGrowth_norm_sq Space3)).pow s
  let g := SchwartzMap.smulLeftCLM ℂ w (carrierBumpFourier β)
  refine (g.memLp q volume).mono
    (weightedMode_measurable
      (spatialCutMode_measurable (carrierBumpFourier β).continuous.measurable 0).aestronglyMeasurable)
    (.of_forall fun k => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply hw, norm_smul]
  simp only [norm_weightedMode, spatialCutMode, ite_true, auxModeWeight, Int.cast_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, one_mul]
  have hbr := QG.Geometry.one_le_bracket k
  have he : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [Real.norm_of_nonneg (show 0 ≤ w k by positivity), show w k = bracket k ^ (s * 2) by
    change (1 + ‖k‖ ^ 2) ^ s = _
    rw [Nat.mul_comm s 2, pow_mul, he]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbr (show s ≤ s * 2 by omega)) (norm_nonneg _)

/-- The zero angular harmonic inverts to the compact cutoff at every phase. -/
theorem evalMode_carrierBump {p : Space3} (β : ContDiffBump p) (Q t : ℝ) (x : Space3) :
    evalMode Q (spatialCutMode (carrierBumpFourier β)) t x = (β x : ℂ) := by
  unfold evalMode
  rw [tsum_eq_single 0]
  · simp only [auxFourierMode, spatialCutMode, Int.cast_zero, zero_mul, zero_add, ite_true]
    exact spatial_inversion (bumpSchwartz β).continuous (bumpSchwartz β).integrable
      (carrierBumpFourier β).integrable (fun _ => rfl) x
  · intro l hl
    simp [auxFourierMode, spatialCutMode, hl]

end QG.Scalar.Geometry.AuxiliaryPrice
