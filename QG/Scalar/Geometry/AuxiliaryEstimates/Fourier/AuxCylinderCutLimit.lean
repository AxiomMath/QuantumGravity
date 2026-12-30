import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGalerkin
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Strong convergence and quantitative high-frequency tails for the
ordinary Fourier cut on the cylindrical frequency measure. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem eventually_mem_cylinderCutSet (p : PhaseFrequency) :
    ∀ᶠ n : ℕ in atTop, p ∈ cylinderCutSet n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max |(p.1 : ℝ)| ‖p.2‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNN : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨((le_max_left _ _).trans hN.le).trans hNN,
    by simpa only [mem_closedBall, dist_zero_right] using ((le_max_right |(p.1 : ℝ)| ‖p.2‖).trans hN.le).trans hNN⟩

theorem tendsto_cylinderCut (v : CylinderL2) :
    Tendsto (fun n => cylinderCut n v) atTop (𝓝 v) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  let d (n : ℕ) := (cylinderCutSet n).indicator (⇑v) - ⇑v
  have hd (n : ℕ) : Measurable (d n) := ((Lp.stronglyMeasurable v).measurable.indicator
    (cylinderCutSet_measurable n)).sub (Lp.stronglyMeasurable v).measurable
  have he (n : ℕ) : eLpNorm (⇑(cylinderCut n v) - ⇑v) 2 phaseFrequencyMeasure =
      eLpNorm (d n) 2 phaseFrequencyMeasure :=
    eLpNorm_congr_ae ((cylinderCut_ae n v).sub EventuallyEq.rfl)
  have hnorm (n : ℕ) : eLpNorm (d n) 2 phaseFrequencyMeasure =
      (∫⁻ p, ‖d n p‖ₑ ^ (2 : ℝ) ∂phaseFrequencyMeasure) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hd n).aestronglyMeasurable]
    rfl
  simp_rw [he, hnorm]
  have hfin : (∫⁻ p, ‖v p‖ₑ ^ (2 : ℝ) ∂phaseFrequencyMeasure) ≠ ∞ := by
    have hv := (Lp.memLp v).eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (Lp.stronglyMeasurable v).aestronglyMeasurable] at hv
    change (∫⁻ p, ‖v p‖ₑ ^ (2 : ℝ) ∂phaseFrequencyMeasure) ^ (1 / 2 : ℝ) ≠ ∞ at hv
    intro h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at hv
    exact hv rfl
  have h := tendsto_lintegral_of_dominated_convergence (μ := phaseFrequencyMeasure)
    (f := fun _ => 0) (F := fun n p => ‖d n p‖ₑ ^ (2 : ℝ)) (fun p => ‖v p‖ₑ ^ (2 : ℝ))
    (fun n => (hd n).enorm.pow_const _) (fun n => Eventually.of_forall (fun p => by
      by_cases hp : p ∈ cylinderCutSet n <;> simp [d, hp])) hfin
    (Eventually.of_forall fun p => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_mem_cylinderCutSet p] with n hn
      simp [d, hn])
  rw [lintegral_zero] at h
  have hx := h.ennrpow_const (1 / 2 : ℝ)
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hx

/-- At order (2m), the uncut tail in cylindrical L² loses the factor
((1+n^2)^{-m}) at cutoff (n). -/
theorem eLpNorm_cylinderCut_sub_le (n m : ℕ) (v : CylinderL2) :
    eLpNorm (⇑(cylinderCut n v) - ⇑v) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (((1 + (n : ℝ) ^ 2) ^ m)⁻¹) *
        eLpNorm (cylinderWeightedMode m (fun l k => v (l, k))) 2 phaseFrequencyMeasure := by
  let c := ((1 + (n : ℝ) ^ 2) ^ m)⁻¹
  let W := cylinderWeightedMode m (fun l k => v (l, k))
  have hc : 0 < c := by dsimp [c]; positivity
  rw [show ENNReal.ofReal c = ‖c‖ₑ by rw [← ofReal_norm, Real.norm_of_nonneg hc.le]]
  rw [← eLpNorm_const_smul c W]
  apply eLpNorm_mono_ae ((Lp.stronglyMeasurable (cylinderCut n v)).aestronglyMeasurable.sub
    (Lp.stronglyMeasurable v).aestronglyMeasurable)
  filter_upwards [cylinderCut_ae n v] with p hp
  by_cases h : p ∈ cylinderCutSet n
  · simp [hp, h]
    positivity
  · have hfreq : (n : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2 := by
      by_cases hl : |(p.1 : ℝ)| ≤ n
      · have hk : (n : ℝ) < ‖p.2‖ := lt_of_not_ge fun hh => h
          ⟨hl, by simpa only [mem_closedBall, dist_zero_right] using hh⟩
        exact (pow_le_pow_left₀ (by positivity) hk.le 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      · have hh : (n : ℝ) < |(p.1 : ℝ)| := lt_of_not_ge hl
        exact ((pow_le_pow_left₀ (by positivity) hh.le 2).trans_eq (sq_abs _)).trans
          (le_add_of_nonneg_right (sq_nonneg _))
    let b := (1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2) ^ m
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hb' : (1 + (n : ℝ) ^ 2) ^ m ≤ b :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hcb : 1 ≤ c * b := (le_inv_mul_iff₀ (by positivity)).mpr (by
      simpa only [one_mul, mul_one] using hb')
    rw [Pi.sub_apply, hp, indicator_of_notMem h, zero_sub, norm_neg, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hc.le]
    change ‖v p‖ ≤ c * ‖(b : ℂ) * v p‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hcb

end QG.Scalar.Geometry.AuxiliaryPrice
