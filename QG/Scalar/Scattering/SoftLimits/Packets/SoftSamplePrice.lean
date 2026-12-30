import QG.Scalar.Scattering.SoftLimits.Packets.SoftJitter
import QG.Scalar.Scattering.Shifts.HardShiftComplexEntry

/-! The row probability measure preserves a uniform active-sample error. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cis_norm from QG.Scalar.Scattering.Shifts.HardShiftFreeSample
open private measurable_shiftGuard from QG.Scalar.Scattering.Shifts.HardShiftMeasurable
open private hardShiftRowMeasure_eq_withDensity from QG.Scalar.Scattering.Shifts.HardShiftSampleBound

/-- The free phase preserves the uniform error bound after integration over
the normalized jitter and angular cap. -/
theorem hardShift_sample_price (c : Constants) (t : ℝ) (k : Shell 3)
    (i : Fin 2) (j : Spins 2) (u : Sector 2) (hu : ∀ s, Measurable (fun p => u p s))
    (A : ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hcap : Canonical.HardShift.ratio k ≠ 0)
    (hdir : ‖direction k‖ = 1)
    (hfuture : ∀ b : ℝ, |b| < 1/2 → future (shifted c k i b))
    (h : ∀ z : Sample, activeSample k z →
      ‖(∑ s : Spins 2, ((∏ m : Fin 2, spinEntry c k i m z.1 z.2 (s m) (j m) : ℝ) : ℂ) *
        u (incoming c k i z.1 z.2) s) - A‖ ≤ ε) :
    ‖(∫ z : Sample, hardShiftFreePhase c t k i z * sample c k i j u z ∂sampleMeasure) -
      cis (t * radius k / c.hbar * emissionAngle k i) *
        shiftChar ((t * radius k / c.hbar) / logFactor c k) * A‖ ≤ ε := by
  let μ := hardShiftRowMeasure k
  let : IsProbabilityMeasure μ := hardShiftRowMeasure_probability k hdir
  let phase := hardShiftFreePhase c t k i
  let B := hardShiftBareSample c k i j u
  let G := fun z : Sample => if activeSample k z ∧ future (shifted c k i z.1) then A else 0
  let F := fun z => phase z * B z
  let F₀ := fun z => phase z * G z
  have hmap : Measurable (fun z : Sample => (k, z)) := measurable_const.prodMk measurable_id
  have hphase : Measurable phase := by
    simpa only [phase, Function.comp_def] using (measurable_hardShiftFreePhase c t i).comp hmap
  have hB : Measurable B := measurable_hardShiftBareSample c k i j (u := u) hu
  have hguard : MeasurableSet {z : Sample | activeSample k z ∧ future (shifted c k i z.1)} :=
    (measurable_shiftGuard c i).preimage hmap
  have hG : Measurable G := measurable_const.piecewise hguard measurable_const
  have hunit (z : Sample) : ‖phase z‖ = 1 := hardShift_cis_norm _
  have hGbound (z : Sample) : ‖F₀ z‖ ≤ ‖A‖ := by
    rw [show F₀ z = phase z * G z from rfl, norm_mul, hunit, one_mul]
    by_cases hz : activeSample k z ∧ future (shifted c k i z.1)
    · simp only [G, ite_eq_left hz, le_refl]
    · simp only [G, ite_eq_right hz, norm_zero, norm_nonneg]
  have hbound (z : Sample) : ‖F z - F₀ z‖ ≤ ε := by
    dsimp only [F, F₀]
    rw [← mul_sub, norm_mul, hunit, one_mul]
    by_cases hz : activeSample k z ∧ future (shifted c k i z.1)
    · simpa only [B, G, hardShiftBareSample, ite_eq_left hz] using h z hz.1
    · simpa only [B, G, hardShiftBareSample, ite_eq_right hz, sub_zero, norm_zero] using hε
  have hF₀ : Integrable F₀ μ := (integrable_const ‖A‖).mono'
    (hphase.mul hG).aestronglyMeasurable (ae_of_all _ hGbound)
  have hD : Integrable (fun z => F z - F₀ z) μ := (integrable_const ε).mono'
    ((hphase.mul hB).sub (hphase.mul hG)).aestronglyMeasurable (ae_of_all _ hbound)
  have hF : Integrable F μ :=
    (hD.add hF₀).congr (ae_of_all μ fun z => sub_add_cancel (F z) (F₀ z))
  have hrow (f : Sample → ℂ) :
      (∫ z, phase z * ((hardShiftRowWeight k z : ℂ) * f z) ∂sampleMeasure) =
        ∫ z, phase z * f z ∂μ := by
    have hW : Measurable (fun z => (hardShiftRowWeight k z).toNNReal) :=
      (measurable_hardShiftRowWeight k).real_toNNReal
    change _ = ∫ z, phase z * f z ∂hardShiftRowMeasure k
    rw [hardShiftRowMeasure_eq_withDensity, integral_withDensity_eq_integral_smul hW]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [NNReal.smul_def, Complex.real_smul,
      Real.coe_toNNReal _ (hardShiftRowWeight_nonneg k z), mul_left_comm]
  have hsample :
      (∫ z, phase z * sample c k i j u z ∂sampleMeasure) = ∫ z, F z ∂μ := by
    simpa only [hardShiftSample_eq_bare] using hrow B
  have hguarded (z : Sample) :
      (hardShiftRowWeight k z : ℂ) * G z =
        if activeSample k z ∧ future (shifted c k i z.1) then
          (hardShiftRowWeight k z : ℂ) * A else 0 := by
    simp only [G, mul_ite, mul_zero]
  have hconstant :
      (∫ z, phase z * ((hardShiftRowWeight k z : ℂ) * G z) ∂sampleMeasure) =
        cis (t * radius k / c.hbar * emissionAngle k i) *
          shiftChar ((t * radius k / c.hbar) / logFactor c k) * A := by
    simp_rw [hguarded]
    exact hardShiftFreePhase_sample_constant c t k i A hcap hdir hfuture
  change ‖(∫ z, phase z * sample c k i j u z ∂sampleMeasure) -
    cis (t * radius k / c.hbar * emissionAngle k i) *
      shiftChar ((t * radius k / c.hbar) / logFactor c k) * A‖ ≤ ε
  rw [hsample, ← hconstant, hrow G]
  change ‖(∫ z, F z ∂μ) - ∫ z, F₀ z ∂μ‖ ≤ ε
  rw [← integral_sub hF hF₀]
  have hμ : μ.real Set.univ = 1 := by simp [measureReal_def]
  simpa only [hμ, mul_one] using
    (norm_integral_le_of_norm_le_const (ae_of_all μ hbound))

end QG.Scalar.Scattering
