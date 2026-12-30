import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail

/-! Signed physical-space Duhamel for the phase mean of the projected wave. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private abs_sub_le_of_mem_uIcc from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoff

/-- The physical mean wave's inhomogeneous term on a signed time interval. -/
def carrierMeanKirchhoffDuhamel (t : ℝ) (x : Space3) (F : ℝ → Space3 → ℂ) : ℂ :=
  ∫ s in 0..t, (↑(t - s) : ℂ) * ∫ ω, F s (x + (t - s) • ω) ∂carrierKirchhoffSphere

private theorem continuousOn_cylinderCutWaveSine_apply (Q : ℝ) (n : ℕ) (t : ℝ)
    (F : ℝ → CylinderL2) (hF : ContinuousOn F (uIcc 0 t)) :
    ContinuousOn (fun s => cylinderCutWaveSine Q n (t - s) (F s)) (uIcc 0 t) := by
  have hS : Continuous (cylinderCutWaveSine Q n) :=
    continuous_iff_continuousAt.mpr fun s => (cylinderCutWaveSine_hasDerivAt Q n s).continuousAt
  exact (hS.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply hF

theorem carrierCutMeanReadout_waveSine (Q : ℝ) (n : ℕ) (r : ℝ) (x : Space3) (f : CylinderL2) :
    carrierCutMeanReadout n x (cylinderCutWaveSine Q n r f) =
      (r : ℂ) * ∫ ω, carrierCutMeanReadout n (x + r • ω) f ∂carrierKirchhoffSphere := by
  simp only [carrierCutMeanReadout_apply]
  apply Eq.trans _ (carrierMeanReadout_cylinderSineMultiplier Q r
    (fun l k => cylinderCut n f (l,k)) x (integrable_cylinderCut_zeroMode n f))
  apply carrierMeanReadout_congr _ x
  refine cylinder_ae_section (f := ⇑(cylinderCut n (cylinderCutWaveSine Q n r f)))
    (g := fun p => cylinderSineMultiplier Q r p * cylinderCut n f p) ?_ 0
  filter_upwards [cylinderCut_ae n (cylinderCutWaveSine Q n r f),
    cylinderCutWaveSine_ae_cut Q n r f, cylinderCut_ae n f] with p hp hs hf
  classical
  by_cases h : p ∈ cylinderCutSet n
  · rwa [hp, indicator_of_mem h]
  · rw [hp, indicator_of_notMem h, hf, indicator_of_notMem h, mul_zero]

/-- Point evaluation of the zero angular mode commutes with the signed
Hilbert-space Duhamel integral on the original cutoff. -/
theorem carrierCutMeanReadout_duhamel (Q : ℝ) (n : ℕ) (t : ℝ) (x : Space3)
    (F : ℝ → CylinderL2) (hF : ContinuousOn F (uIcc 0 t)) :
    carrierCutMeanReadout n x (∫ s in 0..t, cylinderCutWaveSine Q n (t-s) (F s)) =
      carrierMeanKirchhoffDuhamel t x (fun s y => carrierCutMeanReadout n y (F s)) := by
  rw [← (carrierCutMeanReadout n x).intervalIntegral_comp_comm
    (continuousOn_cylinderCutWaveSine_apply Q n t F hF).intervalIntegrable]
  simp only [carrierMeanKirchhoffDuhamel, carrierCutMeanReadout_waveSine]

/-- The exact signed physical-space formula for the phase mean of
any solution of the projected Hilbert wave equation. -/
theorem carrierCutMeanReadout_value_eq_duhamel (Q : ℝ) (n : ℕ) (t : ℝ) (x : Space3)
    (u v F : ℝ → CylinderL2) (hproj : cylinderCut n (u t) = u t)
    (hu : ∀ s ∈ uIcc 0 t, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ uIcc 0 t, HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : ContinuousOn F (uIcc 0 t)) :
    carrierCutMeanReadout n x (u t) =
      carrierCutMeanReadout n x (cylinderCutWaveCos Q n t (u 0)) +
      carrierCutMeanReadout n x (cylinderCutWaveSine Q n t (v 0)) +
      carrierMeanKirchhoffDuhamel t x (fun s y => carrierCutMeanReadout n y (F s)) := by
  rw [cylinderCutValue_eq_duhamel Q n t u v F hproj hu hv hF, map_add, map_add,
    carrierCutMeanReadout_duhamel Q n t x F hF]

/-- The cutoff source consists of the genuine mean, the sharp Fourier
projection tail, and the cutoff readout of the discrepancy in the forcing. -/
theorem carrierCutMeanReadout_eq_source_add_defects (n : ℕ) (x : Space3) (F U : CylinderL2)
    (hU : Integrable (fun k => U (0,k)) volume) :
    carrierCutMeanReadout n x F = carrierMeanReadout (fun l k => U (l,k)) x +
      carrierMeanReadout (fun l k => (cylinderCut n U - U) (l,k)) x +
      carrierCutMeanReadout n x (F - U) := by
  have htail : carrierMeanReadout (fun l k => (cylinderCut n U - U) (l,k)) x =
      carrierMeanReadout (fun l k => cylinderCut n U (l,k)) x -
      carrierMeanReadout (fun l k => U (l,k)) x :=
    (carrierMeanReadout_congr (cylinder_ae_section (Lp.coeFn_sub (cylinderCut n U) U) 0) x).trans
      (carrierMeanReadout_sub x (integrable_cylinderCut_zeroMode n U) hU)
  rw [htail, ← carrierCutMeanReadout_apply, map_sub]
  abel


/-- The physical Duhamel identity with the unprojected zero-mode density
and both discrepancies displayed under the spherical average. -/
theorem carrierCutMeanReadout_duhamel_eq_source_add_defects (Q : ℝ) (n : ℕ) (t : ℝ) (x : Space3)
    (F U : ℝ → CylinderL2) (hF : ContinuousOn F (uIcc 0 t))
    (hU : ∀ s ∈ uIcc 0 t, Integrable (fun k => U s (0,k)) volume) :
    carrierCutMeanReadout n x (∫ s in 0..t, cylinderCutWaveSine Q n (t-s) (F s)) =
      carrierMeanKirchhoffDuhamel t x (fun s y => carrierMeanReadout (fun l k => U s (l,k)) y +
        carrierMeanReadout (fun l k => (cylinderCut n (U s) - U s) (l,k)) y +
        carrierCutMeanReadout n y (F s - U s)) := by
  rw [carrierCutMeanReadout_duhamel Q n t x F hF]
  apply intervalIntegral.integral_congr
  intro s hs
  apply congrArg ((↑(t-s) : ℂ) * ·)
  exact integral_congr_ae (.of_forall fun ω =>
    carrierCutMeanReadout_eq_source_add_defects n (x + (t-s) • ω) (F s) (U s) (hU s hs))

/-- A high ordinary cylindrical Fourier norm controls the pointwise
phase mean of the discarded tail, uniformly in position and carrier. -/
theorem exists_carrierMeanReadout_cut_tail_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (n h : ℕ) (f : CylinderL2) (x : Space3),
      ‖carrierMeanReadout (fun l k => (cylinderCut n f - f) (l,k)) x‖ₑ ≤
        K * ENNReal.ofReal (((1 + (n : ℝ)^2)^h)⁻¹) *
          eLpNorm (cylinderWeightedMode (2 + h) (fun l k => f (l,k))) 2 phaseFrequencyMeasure := by
  obtain ⟨K, hK, hprice⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨‖(auxFourierNormalization : ℂ)‖ₑ * K, ENNReal.mul_lt_top enorm_lt_top hK, ?_⟩
  intro n h f x
  let g (l : ℤ) (k : Space3) := (cylinderCut n f - f) (l,k)
  have hg (l : ℤ) : Measurable (g l) :=
    (Lp.stronglyMeasurable (cylinderCut n f - f)).measurable.comp (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * modeSourceNorm 0 1 g :=
      carrierMeanReadout_enorm_le x (hg 0).aestronglyMeasurable
    _ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ *
        (K * eLpNorm (cylinderWeightedMode 2 g) 2 phaseFrequencyMeasure) :=
      mul_le_mul_right ((le_max_left _ _).trans (hprice 0 hg)) _
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (eLpNorm_cylinderWeightedMode_cut_sub_le n 2 h f) K) _

/-- The signed pointwise source estimate keeps the cutoff discrepancy
and the discarded Fourier tail as separate contributions. -/
theorem exists_carrierMeanKirchhoffDuhamel_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n h : ℕ) {t T : ℝ}, |t| ≤ T →
      ∀ (x : Space3) (F U : ℝ → CylinderL2) (M E J : ℝ → ℝ),
      ContinuousOn F (uIcc 0 t) →
      ContinuousOn M (uIcc 0 t) → ContinuousOn E (uIcc 0 t) → ContinuousOn J (uIcc 0 t) →
      (∀ s ∈ uIcc 0 t, Integrable (fun k => U s (0,k)) volume) →
      (∀ s ∈ uIcc 0 t, ∀ y, ‖carrierMeanReadout (fun l k => U s (l,k)) y‖ ≤ M s) →
      (∀ s ∈ uIcc 0 t, ∀ y, ‖carrierCutMeanReadout n y (F s - U s)‖ ≤ E s) →
      (∀ s ∈ uIcc 0 t, 0 ≤ J s ∧
        eLpNorm (cylinderWeightedMode (2 + h) (fun l k => U s (l,k))) 2 phaseFrequencyMeasure ≤
          ENNReal.ofReal (J s)) →
      ‖carrierMeanKirchhoffDuhamel t x (fun s y => carrierCutMeanReadout n y (F s))‖ ≤
        T * ∫ s in Ι 0 t, (M s + E s + K * (((1 + (n : ℝ)^2)^h)⁻¹) * J s) := by
  obtain ⟨K, hK, htail⟩ := exists_carrierMeanReadout_cut_tail_bound
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n h t T ht x F U M E J hF hM hE hJ hU hM' hE' hJ'
  let Q : ℝ := 0
  let B : ℝ := (((1 + (n : ℝ)^2)^h)⁻¹)
  let b (s : ℝ) := M s + E s + K.toReal * B * J s
  let _ : IsProbabilityMeasure carrierKirchhoffSphere := carrierKirchhoffSphere_probability
  let g (s : ℝ) := carrierCutMeanReadout n x (cylinderCutWaveSine Q n (t-s) (F s))
  have hg : ContinuousOn g (uIcc 0 t) :=
    (carrierCutMeanReadout n x).continuous.comp_continuousOn
      (continuousOn_cylinderCutWaveSine_apply Q n t F hF)
  have hb : ContinuousOn (fun s => T * b s) (uIcc 0 t) :=
    ((hM.add hE).add (hJ.const_mul _)).const_mul T
  have hpoint (s : ℝ) (hs : s ∈ uIcc 0 t) (y : Space3) :
      ‖carrierCutMeanReadout n y (F s)‖ ≤ b s := by
    have hv := (htail n h (U s) y).trans (mul_le_mul_right (hJ' s hs).2 _)
    have hf : K * ENNReal.ofReal B * ENNReal.ofReal (J s) ≠ ∞ := by finiteness
    have hh := ENNReal.toReal_mono hf hv
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ B), ENNReal.toReal_ofReal (hJ' s hs).1] at hh
    rw [carrierCutMeanReadout_eq_source_add_defects n y (F s) (U s) (hU s hs)]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (hM' s hs y) hh)) (hE' s hs y)).trans_eq (by unfold b; ring))
  have hgpoint (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖g s‖ ≤ T * b s := by
    have hI := norm_integral_le_of_norm_le_const (μ := carrierKirchhoffSphere)
      (f := fun ω => carrierCutMeanReadout n (x + (t-s) • ω) (F s))
      (.of_forall fun ω => hpoint s hs _)
    change ‖carrierCutMeanReadout n x (cylinderCutWaveSine Q n (t-s) (F s))‖ ≤ _
    rw [carrierCutMeanReadout_waveSine, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((abs_sub_le_of_mem_uIcc hs).trans ht) (by simpa [measureReal_def] using hI)
      (norm_nonneg _) ((abs_nonneg t).trans ht)
  have ha : ∀ᵐ s ∂volume.restrict (Ι 0 t), ‖g s‖ ≤ T * b s :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun s hs => hgpoint s (uIoc_subset_uIcc hs))
  rw [← carrierCutMeanReadout_duhamel Q n t x F hF, ←
    (carrierCutMeanReadout n x).intervalIntegral_comp_comm
    (continuousOn_cylinderCutWaveSine_apply Q n t F hF).intervalIntegrable, ← integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g)).trans
    (integral_mono_ae (intervalIntegrable_iff.mp hg.intervalIntegrable).norm
      (intervalIntegrable_iff.mp hb.intervalIntegrable) ha)

/-- The ordinary spatial derivative of the sharp projection error has
one additional weighted order in its tail estimate. -/
theorem exists_fderiv_carrierMeanReadout_cut_tail_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (n h : ℕ) (f : CylinderL2) (x : Space3) (i : Axis),
      eLpNorm (cylinderWeightedMode (3 + h) (fun l k => f (l,k))) 2 phaseFrequencyMeasure < ∞ →
      ‖fderiv ℝ (carrierMeanReadout (fun l k => (cylinderCut n f - f) (l,k))) x (axis i)‖ₑ ≤
        K * ENNReal.ofReal (((1 + (n : ℝ)^2)^h)⁻¹) *
          eLpNorm (cylinderWeightedMode (3 + h) (fun l k => f (l,k))) 2 phaseFrequencyMeasure := by
  obtain ⟨K, hK, hprice⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨‖(auxFourierNormalization : ℂ)‖ₑ * K, ENNReal.mul_lt_top enorm_lt_top hK, ?_⟩
  intro n h f x i hW
  let d := cylinderCut n f - f
  let g (l : ℤ) (k : Space3) := d (l,k)
  have hd : Measurable d := (Lp.stronglyMeasurable d).measurable
  have hg (l : ℤ) : Measurable (g l) := hd.comp (measurable_const.prodMk measurable_id)
  have hcut := eLpNorm_cylinderWeightedMode_cut_sub_le n 3 h f
  have hgW : MemLp (cylinderWeightedMode 3 g) 2 phaseFrequencyMeasure :=
    hcut.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW)
  have hgL := (developedSource_prices_finite_of_cylinderL2 1 hg hgW).1
  rw [fderiv_carrierMeanReadout_apply_axis g x i hg hgL, ← evalMode_carrierMeanMode 0 0]
  calc
    _ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ *
        modeSourceNorm 0 1 (carrierMeanMode (phaseModeDerivative 0 i g)) :=
      evalMode_enorm_le 0 0 x
        (fun l => (carrierMeanMode_measurable (phaseModeDerivative_measurable 0 i hg) l).aestronglyMeasurable)
    _ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * (K * eLpNorm
        (cylinderWeightedMode 3 g) 2 phaseFrequencyMeasure) :=
      mul_le_mul_right ((modeSourceNorm_mean_derivative_le 0 i 0 1 hg).trans
        ((le_max_left _ _).trans (hprice 1 hg))) _
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right hcut K) _

/-- The ordinary first derivative of the sharp projection error is
controlled in operator norm, so radial directions on the sphere are
covered by the same ordinary Fourier weight. -/
theorem exists_enorm_fderiv_carrierMeanReadout_cut_tail_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (n h : ℕ) (f : CylinderL2) (x : Space3),
      eLpNorm (cylinderWeightedMode (3 + h) (fun l k => f (l,k))) 2 phaseFrequencyMeasure < ∞ →
      ‖fderiv ℝ (carrierMeanReadout (fun l k => (cylinderCut n f - f) (l,k))) x‖ₑ ≤
        K * ENNReal.ofReal (((1 + (n : ℝ)^2)^h)⁻¹) *
          eLpNorm (cylinderWeightedMode (3 + h) (fun l k => f (l,k))) 2 phaseFrequencyMeasure := by
  obtain ⟨K, hK, hi⟩ := exists_fderiv_carrierMeanReadout_cut_tail_bound
  refine ⟨3 * K, ENNReal.mul_lt_top (by norm_num) hK, ?_⟩
  intro n h f x hW
  let B := K * ENNReal.ofReal (((1 + (n : ℝ)^2)^h)⁻¹) *
    eLpNorm (cylinderWeightedMode (3 + h) (fun l k => f (l,k))) 2 phaseFrequencyMeasure
  let A := fderiv ℝ (carrierMeanReadout (fun l k => (cylinderCut n f - f) (l,k))) x
  have hB : B ≠ ∞ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top) hW).ne
  have hAxis (i : Axis) : ‖A (axis i)‖ ≤ B.toReal := by
    simpa only [toReal_enorm] using ENNReal.toReal_mono hB (hi n h f x i hW)
  have hA : ‖A‖ ≤ 3 * B.toReal := by
    apply A.opNorm_le_bound (by positivity)
    intro y
    conv_lhs => rw [← QG.Geometry.axis_sum y]
    rw [map_sum]
    calc
      _ ≤ ∑ i : Axis, ‖A (y i • axis i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Axis, ‖y‖ * B.toReal := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul, norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le y i) (hAxis i) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [Axis, nsmul_eq_mul]; ring
  simpa only [B, ← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hB, ofReal_norm] using ENNReal.ofReal_le_ofReal hA

end QG.Scalar.Geometry.AuxiliaryPrice
