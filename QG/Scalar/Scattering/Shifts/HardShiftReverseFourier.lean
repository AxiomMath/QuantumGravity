import QG.Scalar.Scattering.Shifts.HardShiftReverseRow

/-! The reverse oscillatory integral in the outgoing lab energy. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_cis_norm hardShift_cis_add
  from QG.Scalar.Scattering.Shifts.HardShiftFreeSample

private theorem conj_cis_reverse (x : ℝ) : conj (cis x) = cis (-x) := by
  simp [cis, ← Complex.exp_conj]

theorem hardShiftOutgoingFourier_tendsto {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {h : ℝ} (hh : 0 < h) (e : ℝ)
    {F : ℝ × X → ℂ} (hF : Integrable F ((volume : Measure ℝ).prod μ)) :
    Tendsto (fun t : ℝ => ∫ y : ℝ × X, conj (cis (t * (y.1-e) / h)) * F y
      ∂(volume : Measure ℝ).prod μ) (cocompact ℝ) (𝓝 0) := by
  let f : ℝ → ℂ := fun E => ∫ y : X, F (E,y) ∂μ
  let slope := h⁻¹
  have hs : 0 < slope := inv_pos.mpr hh
  have hfreq : Tendsto (fun t : ℝ => t * slope / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun t : ℝ => ‖t * slope / (2 * Real.pi)‖) (cocompact ℝ) atTop
    simp only [norm_div, norm_mul, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact (tendsto_norm_cocompact_atTop.atTop_mul_const hs).atTop_div_const (by positivity)
  have hnorm : Tendsto (fun t : ℝ => ‖𝓕 f (t * slope / (2 * Real.pi))‖)
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero] using ((Real.zero_at_infty_fourier f).comp hfreq).norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply hnorm.congr
  intro t
  have hfactor (y : ℝ × X) :
      conj (cis (t * (y.1-e) / h)) = cis (t*e / h) * cis (-(t * slope * y.1)) := by
    rw [conj_cis_reverse, ← hardShift_cis_add]
    congr 1
    simp only [slope, div_eq_mul_inv]
    ring
  have hmul : Integrable (fun y : ℝ × X => cis (-(t * slope * y.1)) * F y)
      ((volume : Measure ℝ).prod μ) := by
    have hm : Measurable (fun y : ℝ × X => cis (-(t * slope * y.1))) := by
      unfold cis
      fun_prop
    apply hF.norm.mono' (hm.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    exact ae_of_all _ fun y => by
      change ‖cis (-(t * slope * y.1)) * F y‖ ≤ _
      rw [norm_mul, hardShift_cis_norm, one_mul]
  calc
    _ = ‖∫ E : ℝ, cis (-(t * slope * E)) * f E‖ := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun E => by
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
      rw [heq]

local instance reverseFourierPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseFourierLegSFinite : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

theorem hardShiftReverseRow_tendsto_pointwise (c : Constants) (B D : ℝ)
    (v : Space3) (i : Fin 2) (a : Spins 3) (s : Spins 2) (w : Sector 3) (z : Sample)
    (hI : Integrable (fun o : HardShiftOutgoingFibre =>
      (hardShiftReverseCoeff c B D v i a s o z : ℂ) *
        w (hardShiftOutputMap (hardShiftToOutput v o)) a) hardShiftOutgoingFibreMeasure) :
    Tendsto (fun t => hardShiftReverseRow c B D t v i a s w z) (cocompact ℝ) (𝓝 0) := by
  simpa only [hardShiftReverseRow, hardShiftOutgoingFibreMeasure, mul_assoc] using
    hardShiftOutgoingFourier_tendsto (occupationLegMeasure.prod phaseTwo) c.quantum z.1 hI

end QG.Scalar.Scattering
