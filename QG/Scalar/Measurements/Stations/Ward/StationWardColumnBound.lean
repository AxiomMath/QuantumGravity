import QG.Scalar.Measurements.Stations.Waves.StationWaveColumnPrice
import QG.Scalar.Measurements.Stations.Waves.StationWaveAnnular
import QG.Scalar.Measurements.Stations.Waves.StationWaveColumnNorm

/-! A joint complex bound for the two Ward time columns. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The pointwise bound on the combined column controls its complex
pairing with the radial input. -/
theorem stationWardColumnBound {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    {X Y : ℝ → ℂ} (hX : ContinuousOn X (Icc 0 b)) (hY : ContinuousOn Y (Icc 0 b))
    (size : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 b → ‖X r + Complex.I * Y r‖ ≤ M)
    {y : Lp ℂ 2 (volume : Measure ℝ)} (hy : StationWaveAnnular y) :
    ‖(∫ r in Ioo (0:ℝ) b, X r * y r) + Complex.I * (∫ r in Ioo (0:ℝ) b, Y r * y r)‖ ≤
       Real.sqrt b * M * ‖y‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) b)
  let U (r : ℝ) := X r + Complex.I * Y r
  have hU : ContinuousOn U (Icc 0 b) := hX.add (continuousOn_const.mul hY)
  have hLp {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 b)) : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm
      ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo)).mpr
    exact (hg.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  obtain ⟨f, hf, _, _, hRep⟩ := hy
  have hyLp : MemLp (⇑y) 2 μ :=
    (memLp_congr_ae (ae_restrict_of_ae hRep)).mpr (hLp hf.continuous.continuousOn)
  have hULp := hLp hU
  have hXy : Integrable (fun r => X r * y r) μ := (hLp hX).integrable_mul hyLp
  have hYy : Integrable (fun r => Y r * y r) μ := (hLp hY).integrable_mul hyLp
  have hCombine : (∫ r, U r * y r ∂μ) =
      (∫ r, X r * y r ∂μ) + Complex.I * (∫ r, Y r * y r ∂μ) := by
    simp only [U, add_mul, mul_assoc]
    rw [integral_add hXy (hYy.const_mul Complex.I), integral_const_mul]
  have hUSq : (∫ r, ‖U r‖^2 ∂μ) ≤ b * M^2 := by
    have hAE : ∀ᵐ r ∂μ, ‖U r‖^2 ≤ M^2 :=
      (ae_restrict_iff' measurableSet_Ioo).mpr
        (size.mono fun r hr hIn => pow_le_pow_left₀ (norm_nonneg _) (hr hIn) 2)
    have hConst : Integrable (fun _ : ℝ => M^2) μ := integrableOn_const measure_Ioo_lt_top.ne
    calc
      _ ≤ ∫ r in Ioo (0 : ℝ) b, M^2 :=
        integral_mono_ae (hULp.integrable_norm_pow (by decide)) hConst hAE
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hb.le, sub_zero, smul_eq_mul]
  have hUNorm : Real.sqrt (∫ r, ‖U r‖^2 ∂μ) ≤ Real.sqrt b * M := by
    refine (Real.sqrt_le_sqrt hUSq).trans_eq ?_
    rw [Real.sqrt_mul hb.le, Real.sqrt_sq hM]
  have hyWhole : (∫ r : ℝ, ‖y r‖^2) = ‖y‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) y, L2.inner_def, ← integral_re (L2.integrable_inner y y)]
    exact integral_congr_ae (ae_of_all _ fun r => norm_sq_eq_re_inner (𝕜 := ℂ) (y r))
  have hyNorm : Real.sqrt (∫ r, ‖y r‖^2 ∂μ) ≤ ‖y‖ := by
    have h := setIntegral_le_integral (s := Ioo (0 : ℝ) b)
      ((Lp.memLp y).integrable_norm_pow (by decide)) (ae_of_all _ fun _ => sq_nonneg _)
    simpa only [hyWhole, Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt h
  have hCS : (∫ r, ‖U r‖ * ‖y r‖ ∂μ) ≤
      Real.sqrt (∫ r, ‖U r‖^2 ∂μ) * Real.sqrt (∫ r, ‖y r‖^2 ∂μ) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using
      integral_mul_norm_le_Lp_mul_Lq (f := U) (g := ⇑y) Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using hULp)
        (by simpa only [ENNReal.ofReal_ofNat] using hyLp)
  change ‖(∫ r, X r * y r ∂μ) + Complex.I * (∫ r, Y r * y r ∂μ)‖ ≤ _
  rw [← hCombine]
  calc
    _ ≤ ∫ r, ‖U r‖ * ‖y r‖ ∂μ := by
      simpa only [norm_mul] using norm_integral_le_integral_norm (μ := μ) (fun r => U r * y r)
    _ ≤ _ := hCS
    _ ≤ _ := mul_le_mul hUNorm hyNorm (Real.sqrt_nonneg _) (by positivity)

end QG.Scalar.Measurements.Stations
