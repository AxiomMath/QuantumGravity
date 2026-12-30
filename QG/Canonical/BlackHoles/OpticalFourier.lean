import QG.ScalarModel.BlackHoles.Barriers
import Mathlib.Analysis.Fourier.LpSpace

/-! The optical wave transforms in angular frequency, including sharp
frequency restrictions. Both transforms act on Lebesgue L². -/

noncomputable section
open Filter MeasureTheory
open scoped FourierTransform SchwartzMap

namespace QG.Canonical.OpticalFourier

open ScalarModel ScalarModel.BH

private def scale : ℝ := 2 * Real.pi

private theorem scale_pos : 0 < scale := by
  unfold scale
  positivity

private theorem scale_map :
    Measure.map (fun v : ℝ => v/scale) volume = ENNReal.ofReal scale • volume := by
  simpa [div_eq_mul_inv, smul_eq_mul, mul_comm, abs_of_pos scale_pos] using
    Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero scale_pos.ne')

private theorem scale_quasi :
    Measure.QuasiMeasurePreserving (fun v : ℝ => v/scale) volume volume := by
  refine ⟨by unfold scale; fun_prop, ?_⟩
  rw [scale_map]
  exact Measure.smul_absolutelyContinuous

private def angularWave (g : Lp ℂ 2 (volume : Measure ℝ)) : Wave :=
  fun v => (Real.sqrt scale)⁻¹ • g (v/scale)

private theorem angularWave_memLp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (angularWave g) 2 volume := by
  have h := (Lp.memLp g).smul_measure (c := ENNReal.ofReal scale) ENNReal.ofReal_ne_top
  rw [← scale_map] at h
  exact (h.comp_of_map scale_quasi.measurable.aemeasurable).const_smul (Real.sqrt scale)⁻¹

/-- Negative phase, with the output written in angular-frequency units. -/
def synthesis (g : Wave) : Wave := by
  classical
  exact if h : MemLp g 2 volume then angularWave (𝓕 (h.toLp g)) else 0

/-- Positive phase with the same (2π)⁻¹ᐟ² normalization. -/
def analysis (g : Wave) : Wave := by
  classical
  exact if h : MemLp g 2 volume then angularWave (𝓕⁻ (h.toLp g)) else 0

theorem synthesis_memLp {g : Wave} (hg : MemLp g 2 volume) :
    MemLp (synthesis g) 2 volume := by
  simpa only [synthesis, dite_eq_left hg] using angularWave_memLp (𝓕 (hg.toLp g))

theorem analysis_memLp {g : Wave} (hg : MemLp g 2 volume) :
    MemLp (analysis g) 2 volume := by
  simpa only [analysis, dite_eq_left hg] using angularWave_memLp (𝓕⁻ (hg.toLp g))

theorem window_memLp {w : ℝ → ℝ} {g : Wave} (hw : Continuous w)
    (hbound : ∀ t, |w t| ≤ 1) (hg : MemLp g 2 volume) :
    MemLp (fun t => w t • g t) 2 volume := by
  have hTop : MemLp w ⊤ volume := memLp_top_of_bound hw.aestronglyMeasurable 1
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hbound t)
  exact hTop.smul hg

private theorem angularWave_eq_zero {g : Lp ℂ 2 (volume : Measure ℝ)}
    (h : angularWave g =ᵐ[volume] (0 : Wave)) : g = 0 := by
  apply Lp.ext
  have hscale : Measure.QuasiMeasurePreserving (fun v : ℝ => scale*v) volume volume := by
    simpa only [smul_eq_mul] using
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) scale_pos.ne'
  filter_upwards [hscale.ae h, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))]
    with v hv hzero
  change (Real.sqrt scale)⁻¹ • g (scale*v/scale) = (0:ℂ) at hv
  rw [mul_div_cancel_left₀ v scale_pos.ne'] at hv
  have hs : (Real.sqrt scale)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 scale_pos).ne'
  rw [hzero]
  exact (smul_eq_zero.mp hv).resolve_left hs

theorem analysis_nonzero {g : Wave} (hg : MemLp g 2 volume)
    (hn : ¬ g =ᵐ[volume] (0 : Wave)) : ¬ analysis g =ᵐ[volume] (0 : Wave) := by
  intro h
  rw [analysis, dite_eq_left hg] at h
  have hLp : hg.toLp g = 0 := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).symm.injective
    have hFourier := angularWave_eq_zero h
    change (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg.toLp g) = 0 at hFourier
    rw [hFourier, map_zero]
  exact hn (hg.coeFn_toLp.symm.trans (hLp ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)))

private theorem synthesis_kernel (g : Wave) (t : ℝ) :
    𝓕 g (t/scale) = ∫ k, cis (-k*t) * g k := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with k
  have phase : -2 * Real.pi * k * (t/scale) = -k*t := by
    unfold scale
    field_simp [Real.pi_ne_zero]
  simp only [cis, smul_eq_mul, phase, mul_comm Complex.I]

private theorem analysis_kernel (g : Wave) (k : ℝ) :
    𝓕⁻ g (k/scale) = ∫ t, cis (k*t) * g t := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  have phase : -2 * Real.pi * t * -(k/scale) = k*t := by
    unfold scale
    field_simp [Real.pi_ne_zero]
  simp only [cis, smul_eq_mul, phase, mul_comm Complex.I]

theorem synthesis_schwartz (g : 𝓢(ℝ, ℂ)) :
    synthesis g =ᵐ[volume] fun t =>
      (Real.sqrt (2 * Real.pi))⁻¹ • ∫ k, cis (-k*t) * g k := by
  have hg : MemLp (g : Wave) 2 volume := g.memLp 2 volume
  rw [synthesis, dite_eq_left hg]
  have hLp : hg.toLp (g : Wave) = g.toLp 2 (volume : Measure ℝ) := rfl
  rw [hLp, SchwartzMap.toLp_fourier_eq]
  have he := (𝓕 g).coeFn_toLp 2 (volume : Measure ℝ)
  filter_upwards [scale_quasi.ae he] with t ht
  change (Real.sqrt scale)⁻¹ • ((𝓕 g).toLp 2 (volume : Measure ℝ)) (t/scale) = _
  rw [ht]
  exact congrArg ((Real.sqrt scale)⁻¹ • ·) (synthesis_kernel (g : Wave) t)

theorem analysis_schwartz (g : 𝓢(ℝ, ℂ)) :
    analysis g =ᵐ[volume] fun k =>
      (Real.sqrt (2 * Real.pi))⁻¹ • ∫ t, cis (k*t) * g t := by
  have hg : MemLp (g : Wave) 2 volume := g.memLp 2 volume
  rw [analysis, dite_eq_left hg]
  have hLp : hg.toLp (g : Wave) = g.toLp 2 (volume : Measure ℝ) := rfl
  rw [hLp, SchwartzMap.toLp_fourierInv_eq]
  have he := (𝓕⁻ g).coeFn_toLp 2 (volume : Measure ℝ)
  filter_upwards [scale_quasi.ae he] with k hk
  change (Real.sqrt scale)⁻¹ • ((𝓕⁻ g).toLp 2 (volume : Measure ℝ)) (k/scale) = _
  rw [hk, SchwartzMap.fourierInv_coe]
  exact congrArg ((Real.sqrt scale)⁻¹ • ·) (analysis_kernel (g : Wave) k)

end QG.Canonical.OpticalFourier
