import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity and an integral bound for the complex combination of two real fields. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem continuousOn_boxTimeIntegral {l d : ℝ} (hl : 0 < l)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d)) :
    ContinuousOn (fun r => ∫ t in (0:ℝ)..l, F (t,r)) (Icc 0 d) := by
  let c (t : ℝ) : ℝ := projIcc 0 l hl.le t
  have hc : Continuous c := (LipschitzWith.projIcc hl.le).continuous.subtype_val
  have hCont : Continuous (Function.uncurry (fun (r : Icc (0:ℝ) d) t => F (c t,r))) :=
    hF.comp_continuous ((hc.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))
      (fun p => ⟨(projIcc _ _ hl.le p.2).2,p.1.2⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hCont 0 l).congr ?_
  intro r
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hl.le] at ht
  simp only [c, projIcc_of_mem _ ht]

theorem stationWaveBoxPair {l d : ℝ} (hl : 0 < l) (hd : 0 < d)
    {X Z : ℝ × ℝ → ℝ}
    (hc : ContinuousOn (fun p => (X p : ℂ) + Complex.I * (Z p : ℂ))
      (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d)) :
    let g := fun r => ∫ t in (0:ℝ)..l, ‖(X (t,r) : ℂ) + Complex.I * (Z (t,r) : ℂ)‖
    ContinuousOn X (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d) ∧
    ContinuousOn Z (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d) ∧
    ContinuousOn g (Icc (0:ℝ) d) ∧
    (∫ r in (0:ℝ)..d, g r) ≤
      (∫ r in (0:ℝ)..d, ∫ t in (0:ℝ)..l, |X (t,r)|) +
      (∫ r in (0:ℝ)..d, ∫ t in (0:ℝ)..l, |Z (t,r)|) := by
  intro g
  have hX : ContinuousOn X (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d) := by
    simpa [Function.comp_def, Complex.mul_re] using Complex.continuous_re.comp_continuousOn hc
  have hZ : ContinuousOn Z (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d) := by
    simpa [Function.comp_def, Complex.mul_im] using Complex.continuous_im.comp_continuousOn hc
  have hg : ContinuousOn g (Icc (0:ℝ) d) := continuousOn_boxTimeIntegral hl hc.norm
  have hXg := continuousOn_boxTimeIntegral hl hX.abs
  have hZg := continuousOn_boxTimeIntegral hl hZ.abs
  have hSlice {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d))
      {r : ℝ} (hr : r ∈ Icc (0:ℝ) d) :
      IntervalIntegrable (fun t => F (t,r)) volume 0 l :=
    (hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,hr⟩)).intervalIntegrable_of_Icc hl.le
  refine ⟨hX, hZ, hg, ?_⟩
  rw [← intervalIntegral.integral_add (hXg.intervalIntegrable_of_Icc hd.le)
    (hZg.intervalIntegrable_of_Icc hd.le)]
  apply intervalIntegral.integral_mono_on hd.le (hg.intervalIntegrable_of_Icc hd.le)
    ((hXg.add hZg).intervalIntegrable_of_Icc hd.le)
  intro r hr
  simp only [Pi.add_apply]
  rw [← intervalIntegral.integral_add (hSlice hX.abs hr) (hSlice hZ.abs hr)]
  apply intervalIntegral.integral_mono_on hl.le (hSlice hc.norm hr)
    ((hSlice hX.abs hr).add (hSlice hZ.abs hr))
  intro t _
  simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using
    norm_add_le (X (t,r) : ℂ) (Complex.I * (Z (t,r) : ℂ))

end QG.Scalar.Measurements.Stations
