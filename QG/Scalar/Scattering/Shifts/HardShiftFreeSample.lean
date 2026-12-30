import QG.Scalar.Scattering.Shifts.HardShiftNull
import QG.Scalar.Scattering.Shifts.Shift
import Mathlib.MeasureTheory.Integral.Prod

/-! The time phase of each exact hard-shift sample is affine in jitter.
For each integrable sample the two free ends follow from the ordinary
Riemann–Lebesgue lemma in that single real coordinate. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology FourierTransform

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private instance hardShiftSamplePhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem hardShift_cis_norm (u : ℝ) : ‖cis u‖ = 1 := by
  rw [cis, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I u

private theorem hardShift_cis_add (u v : ℝ) : cis (u + v) = cis u * cis v := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem hardShift_shiftPhase (c : Constants) (k : Shell 3) (i : Fin 2)
    (t b : ℝ) :
    t * (energy k - (Canonical.HardShift.shifted c k i b).1) / c.hbar =
      t * (radius k * emissionAngle k i / c.hbar) -
        t * (radius k / (logFactor c k * c.hbar)) * b := by
  unfold Canonical.HardShift.shifted
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem hardShift_tendsto_freeSample (c : Constants) (k : Shell 3) (i : Fin 2)
    (a : Spins 2) (u : Sector 2) (hk : k 2 ≠ 0)
    (hu : Integrable (sample c k i a u) sampleMeasure) :
    Tendsto (fun t : ℝ => ∫ z : Sample,
      cis (t * (energy k - (Canonical.HardShift.shifted c k i z.1).1) / c.hbar) *
        sample c k i a u z ∂sampleMeasure) (cocompact ℝ) (𝓝 0) := by
  let slope := radius k / (logFactor c k * c.hbar)
  let phase := radius k * emissionAngle k i / c.hbar
  let f : ℝ → ℂ := fun b => ∫ n : Angle, sample c k i a u (b,n) ∂phaseTwo
  have hlog : 0 < logFactor c k := by unfold logFactor; positivity
  have hpos : 0 < slope := div_pos (norm_pos_iff.mpr hk) (mul_pos hlog c.quantum)
  have hfreq : Tendsto (fun t : ℝ => t * slope / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun t : ℝ => ‖t * slope / (2 * Real.pi)‖) (cocompact ℝ) atTop
    simp only [norm_div, norm_mul, Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact (tendsto_norm_cocompact_atTop.atTop_mul_const hpos).atTop_div_const (by positivity)
  have hF := (Real.zero_at_infty_fourier f).comp hfreq
  have hnorm : Tendsto (fun t : ℝ => ‖𝓕 f (t * slope / (2 * Real.pi))‖)
      (cocompact ℝ) (𝓝 0) := by simpa only [Function.comp_apply, norm_zero] using hF.norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply hnorm.congr
  intro t
  have hfactor : ∀ z : Sample,
      cis (t * (energy k - (Canonical.HardShift.shifted c k i z.1).1) / c.hbar) =
        cis (t * phase) * cis (-(t * slope * z.1)) := by
    intro z
    rw [hardShift_shiftPhase c k i t z.1, sub_eq_add_neg]
    exact hardShift_cis_add _ _
  have hmul : Integrable (fun z : Sample => cis (-(t * slope * z.1)) * sample c k i a u z)
      sampleMeasure := by
    have hmeas : Measurable (fun z : Sample => cis (-(t * slope * z.1))) := by
      unfold cis
      fun_prop
    apply hu.norm.mono' (hmeas.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      change ‖cis (-(t * slope * z.1)) * sample c k i a u z‖ ≤ _
      rw [norm_mul, hardShift_cis_norm, one_mul]
  calc
    _ = ‖∫ b : ℝ, cis (-(t * slope * b)) * f b‖ := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun b => by
        dsimp only
        rw [smul_eq_mul, cis, mul_comm Complex.I]
        congr 2
        push_cast
        field_simp [Real.pi_ne_zero]
    _ = _ := by
      simp_rw [hfactor, mul_assoc]
      rw [integral_const_mul, norm_mul, hardShift_cis_norm, one_mul]
      have heq := integral_prod _ hmul
      simp only [mul_assoc, integral_const_mul] at heq
      unfold sampleMeasure
      rw [heq]

end QG.Scalar.Scattering
