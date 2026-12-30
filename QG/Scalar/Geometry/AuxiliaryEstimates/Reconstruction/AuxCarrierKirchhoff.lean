import QG.ScalarModel.Observables
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! Signed Kirchhoff source estimates on the physical unit sphere. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def carrierRadialDirection (x : Space3) : Space3 :=
  ‖x‖⁻¹ • x

/-- Solid-angle probability measure, obtained by radial projection
of the normalized Lebesgue measure of the unit ball. -/
def carrierKirchhoffSphere : Measure Space3 :=
  let ballVolume := (volume : Measure Space3).restrict (ball 0 1)
  (ballVolume univ)⁻¹ • ballVolume.map carrierRadialDirection

private theorem measurable_carrierRadialDirection : Measurable carrierRadialDirection :=
  measurable_norm.inv.smul measurable_id

local instance carrierKirchhoffSphere_probability : IsProbabilityMeasure carrierKirchhoffSphere := by
  have hp : (volume : Measure Space3) (ball 0 1) ≠ 0 :=
    (measure_ball_pos volume 0 (by norm_num)).ne'
  have hf : (volume : Measure Space3) (ball 0 1) ≠ ∞ := measure_ball_lt_top.ne
  constructor
  rw [carrierKirchhoffSphere, Measure.smul_apply,
    Measure.map_apply measurable_carrierRadialDirection MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hp hf

theorem ae_norm_le_one_carrierKirchhoffSphere :
    ∀ᵐ ω ∂carrierKirchhoffSphere, ‖ω‖ ≤ 1 := by
  unfold carrierKirchhoffSphere
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff measurable_carrierRadialDirection.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  refine Eventually.of_forall fun ω => ?_
  by_cases hω : ω = 0
  · simp [carrierRadialDirection, hω]
  · rw [carrierRadialDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hω)]

private theorem carrierKirchhoff_integral_bound {K : ℝ × Space3 → ℝ} (hc : Continuous K)
    {t : ℝ} {M : ℝ → ℝ} (hM : ContinuousOn M (uIcc 0 t))
    (hK : ∀ s ∈ uIcc 0 t, ∀ᵐ ω ∂carrierKirchhoffSphere, |K (s, ω)| ≤ M s) :
    |∫ s in 0..t, ∫ ω, K (s, ω) ∂carrierKirchhoffSphere| ≤ ∫ s in Ι 0 t, M s := by
  let k s := ∫ ω, K (s, ω) ∂carrierKirchhoffSphere
  have hkcont : StronglyMeasurable k :=
    hc.measurable.stronglyMeasurable.integral_prod_right'
  have hpt s (hs : s ∈ uIcc 0 t) : ‖k s‖ ≤ M s := by
    have h := norm_integral_le_of_norm_le_const (μ := carrierKirchhoffSphere)
      (f := fun ω => K (s, ω)) (C := M s) ((hK s hs).mono fun ω hω => by
        simpa only [Real.norm_eq_abs] using hω)
    simpa [k] using h
  have hI : IntegrableOn M (Ι 0 t) := intervalIntegrable_iff.mp (hM.intervalIntegrable (μ := volume))
  have hbound : ∀ᵐ s ∂volume.restrict (Ι 0 t), ‖k s‖ ≤ M s :=
    (ae_restrict_iff' measurableSet_uIoc).mpr <|
      Eventually.of_forall fun s hs => hpt s (uIoc_subset_uIcc hs)
  have hkI : IntegrableOn k (Ι 0 t) := hI.mono' hkcont.aestronglyMeasurable hbound
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc
    (μ := volume) (f := k) (a := 0) (b := t)).trans (integral_mono_ae hkI.norm hI hbound)

private theorem abs_sub_le_of_mem_uIcc {s t : ℝ} (hs : s ∈ uIcc 0 t) : |t - s| ≤ |t| := by
  by_cases ht : 0 ≤ t
  · rw [uIcc_of_le ht] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg ht]
    linarith only [hs.1]
  · have ht' := (not_le.mp ht).le
    rw [uIcc_of_ge ht'] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hs.1), abs_of_nonpos ht']
    linarith only [hs.2]

/-- In the first spatial derivative of the Kirchhoff source, the radial
factor is bounded by the slab radius in either time orientation. -/
theorem carrierKirchhoff_space_bound {t T : ℝ} (ht : |t| ≤ T) (x e : Space3)
    (he : ‖e‖ ≤ 1) (D : ℝ × Space3 → Space3 →L[ℝ] ℝ) (hD : Continuous D)
    (M : ℝ → ℝ) (hM : ContinuousOn M (uIcc 0 t))
    (hbound : ∀ s ∈ uIcc 0 t, ∀ y, ‖D (s, y)‖ ≤ M s) :
    |∫ s in 0..t, ∫ ω, (t - s) * D (s, x + (t - s) • ω) e ∂carrierKirchhoffSphere| ≤
      T * ∫ s in Ι 0 t, M s := by
  rw [← integral_const_mul]
  apply carrierKirchhoff_integral_bound
    (K := fun p => (t - p.1) * D (p.1, x + (t - p.1) • p.2) e)
    (M := fun s => T * M s) (by fun_prop) (hM.const_mul T)
  intro s hs
  refine Eventually.of_forall fun ω => ?_
  rw [abs_mul]
  calc
    _ ≤ |t - s| * (‖D (s, x + (t - s) • ω)‖ * ‖e‖) :=
      mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact (D _).le_opNorm e) (abs_nonneg _)
    _ ≤ T * M s := mul_le_mul ((abs_sub_le_of_mem_uIcc hs).trans ht)
      ((mul_le_of_le_one_right (norm_nonneg _) he).trans (hbound s hs _)) (by positivity)
      ((abs_nonneg t).trans ht)

/-- The first time derivative kernel has one undifferentiated source
and one spatially differentiated source, with no term from the moving
upper limit because the original Kirchhoff kernel vanishes there. -/
theorem carrierKirchhoff_time_bound {t T : ℝ} (ht : |t| ≤ T) (x : Space3)
    (F : ℝ × Space3 → ℝ) (D : ℝ × Space3 → Space3 →L[ℝ] ℝ)
    (hF : Continuous F) (hD : Continuous D) (M N : ℝ → ℝ)
    (hM : ContinuousOn M (uIcc 0 t)) (hN : ContinuousOn N (uIcc 0 t))
    (hboundF : ∀ s ∈ uIcc 0 t, ∀ y, |F (s, y)| ≤ M s)
    (hboundD : ∀ s ∈ uIcc 0 t, ∀ y, ‖D (s, y)‖ ≤ N s) :
    |∫ s in 0..t, ∫ ω, (F (s, x + (t - s) • ω) +
        (t - s) * D (s, x + (t - s) • ω) ω) ∂carrierKirchhoffSphere| ≤
      ∫ s in Ι 0 t, (M s + T * N s) := by
  apply carrierKirchhoff_integral_bound (K := fun p =>
    F (p.1, x + (t - p.1) • p.2) + (t - p.1) * D (p.1, x + (t - p.1) • p.2) p.2)
    (M := fun s => M s + T * N s) (by fun_prop) (hM.add (hN.const_mul T))
  intro s hs
  filter_upwards [ae_norm_le_one_carrierKirchhoffSphere] with ω hω
  let y := x + (t - s) • ω
  have hDn : |D (s, y) ω| ≤ ‖D (s, y)‖ := by
    rw [← Real.norm_eq_abs]
    exact ((D (s, y)).le_opNorm ω).trans (mul_le_of_le_one_right (norm_nonneg _) hω)
  calc
    _ ≤ |F (s, y)| + |t - s| * |D (s, y) ω| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ M s + T * N s := add_le_add (hboundF s hs y)
      (mul_le_mul ((abs_sub_le_of_mem_uIcc hs).trans ht) (hDn.trans (hboundD s hs y))
        (abs_nonneg _) ((abs_nonneg t).trans ht))

private theorem hasDerivAt_kirchhoff_upperCorrection {J : ℝ × ℝ → ℝ} {t : ℝ}
    (hJ : ContinuousAt J (t, t)) (hzero : J (t, t) = 0) :
    HasDerivAt (fun τ => ∫ s in t..τ, J (τ, s)) 0 t := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hJ c hc
  filter_upwards [ball_mem_nhds t hδ] with τ hτ
  simp only [mem_ball, Real.dist_eq] at hτ
  rw [Real.norm_eq_abs (τ - t)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have hs' : |s - t| ≤ |τ - t| := by
    have hs' := uIoc_subset_uIcc hs
    by_cases h : t ≤ τ
    · rw [uIcc_of_le h] at hs'
      rw [abs_of_nonneg (sub_nonneg.mpr hs'.1), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hs'.2]
    · have hh := (not_le.mp h).le
      rw [uIcc_of_ge hh] at hs'
      rw [abs_of_nonpos (sub_nonpos.mpr hs'.2), abs_of_nonpos (sub_nonpos.mpr hh)]
      linarith only [hs'.1]
  have hh := hcont (show dist (τ, s) (t, t) < δ by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hτ (hs'.trans_lt hτ))
  rw [hzero, Real.dist_eq, sub_zero] at hh
  exact (Real.norm_eq_abs _).trans_le hh.le

/-- The varying upper endpoint contributes zero to the time derivative
of a Kirchhoff integral with a kernel vanishing at the diagonal. -/
theorem hasDerivAt_carrierKirchhoff_of_frozenEndpoint {J : ℝ × ℝ → ℝ} {t d : ℝ}
    (hJ : Continuous J) (hzero : J (t, t) = 0)
    (hfixed : HasDerivAt (fun τ => ∫ s in 0..t, J (τ, s)) d t) :
    HasDerivAt (fun τ => ∫ s in 0..τ, J (τ, s)) d t := by
  have h' := hfixed.add (hasDerivAt_kirchhoff_upperCorrection hJ.continuousAt hzero)
  refine (add_zero d ▸ h').congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
  have hc : Continuous fun s => J (τ, s) := hJ.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t τ)).symm

end QG.Scalar.Geometry.AuxiliaryPrice
