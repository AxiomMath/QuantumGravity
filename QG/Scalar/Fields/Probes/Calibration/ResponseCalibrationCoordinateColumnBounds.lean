import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateFubiniCore
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleColumn

/-! Fixed-stage integrable envelopes for the five marked physical columns. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Boson.TensorTests
open private modeMeasure from QG.Boson.Removal.Modes
open private responseCalibrationChi_mem responseCalibrationChi_measurable
  responseCalibrationChi_integrable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

private def coordinateOutputTaper (s : ℝ) (pair : Bool) (p : Space3) : ℝ :=
  if pair then responseCalibrationPairTaper s p else responseCalibrationChi s p

private theorem coordinate_outputTaper_measurable (s : ℝ) (pair : Bool) :
    Measurable (coordinateOutputTaper s pair) := by
  cases pair
  · exact responseCalibrationChi_measurable s
  · exact responseCalibrationPairTaper_measurable s

private theorem coordinate_outputTaper_mem (s : ℝ) (pair : Bool) (p : Space3) :
    coordinateOutputTaper s pair p ∈ Icc (0 : ℝ) 1 := by
  cases pair
  · exact responseCalibrationChi_mem s p
  · change responseCalibrationPairTaper s p ∈ Icc (0 : ℝ) 1
    unfold responseCalibrationPairTaper
    by_cases hp : p ∈ (fun k : Space3 => ‖k‖) ⁻¹' Ico s (2*s)
    · rw [indicator_of_mem hp]
      exact ⟨le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _)), min_le_left _ _⟩
    · rw [indicator_of_notMem hp]
      exact ⟨le_rfl, zero_le_one⟩

private theorem coordinate_column_zero_output (c : Constants) (g : Space3 → ℝ)
    (r s : ℝ) (pair : Bool) (mark : Option Bool) (b : Space3)
    (d a : Component) (q p : Space3) (hp : p ∉ responseCalibrationBand s) :
    responseCalibrationLocalColumn c g r s pair mark b d q p a = 0 := by
  have hp' : ‖p‖ ∉ Ico s (2*s) := hp
  cases pair <;> simp [responseCalibrationLocalColumn, responseCalibrationPairTaper,
    responseCalibrationChi, hp']

private theorem coordinate_column_zero_input (c : Constants) (g : Space3 → ℝ)
    (r s : ℝ) (pair : Bool) (mark : Option Bool) (b : Space3)
    (d a : Component) (q p : Space3) (hq : q ∉ responseCalibrationBand s) :
    responseCalibrationLocalColumn c g r s pair mark b d q p a = 0 := by
  have hq' : ‖q‖ ∉ Ico s (2*s) := hq
  simp [responseCalibrationLocalColumn, responseCalibrationChi, hq']

private theorem coordinate_column_measurable (c : Constants) {g : Space3 → ℝ} (hg : Measurable g)
    (r s : ℝ) (pair : Bool) (mark : Option Bool) (b : Space3) (d a : Component) :
    Measurable (fun z : Space3 × Space3 => responseCalibrationLocalColumn c g r s pair mark b d z.1 z.2 a) := by
  exact (((Complex.continuous_ofReal.measurable.comp
      ((coordinate_outputTaper_measurable s pair).comp measurable_snd)).mul
      ((measurable_screenCoordinate d a).comp measurable_snd)).mul
      ((trialWindowKernel_measurable hg b).comp measurable_swap)).mul
    (Complex.continuous_ofReal.measurable.comp
      (((responseCalibrationChi_measurable s).mul
        (responseCalibrationIncident_measurable c s r mark)).comp measurable_fst))

private def coordinateColumnBound (c : Constants) (g : Space3 → ℝ) (r s : ℝ) (mark : Option Bool) : ℝ :=
  6 * (trialFourierScale^2 * ∫ y, ‖g y‖) *
    ((Real.sqrt (c.hbar * (2*s)) / |r|) * responseCalibrationMarkCost c s mark)

private theorem coordinate_columnBound_nonneg (c : Constants) (g : Space3 → ℝ)
    (r : ℝ) {s : ℝ} (hs : 0 < s) (mark : Option Bool) :
    0 ≤ coordinateColumnBound c g r s mark := by
  unfold coordinateColumnBound
  have hG : 0 ≤ ∫ y, ‖g y‖ := integral_nonneg fun _ => norm_nonneg _
  have hmark := responseCalibrationMarkCost_nonneg c hs.le mark
  positivity

private theorem coordinate_column_bound (c : Constants) (g : Space3 → ℝ)
    {r s : ℝ} (hr : r ≠ 0) (hs : 0 < s)
    (pair : Bool) (mark : Option Bool) (b : Space3) (d a : Component) (q p : Space3) :
    ‖responseCalibrationLocalColumn c g r s pair mark b d q p a‖ ≤ coordinateColumnBound c g r s mark := by
  have hT : |coordinateOutputTaper s pair p| ≤ 1 := by
    rw [abs_of_nonneg (coordinate_outputTaper_mem s pair p).1]
    exact (coordinate_outputTaper_mem s pair p).2
  have hX : |responseCalibrationChi s q| ≤ 1 := by
    rw [abs_of_nonneg (responseCalibrationChi_mem s q).1]
    exact (responseCalibrationChi_mem s q).2
  have hI : |responseCalibrationIncident c s r mark q| =
      |responseCalibrationIncident c s |r| mark q| := by
    by_cases hq : q ∈ (fun k : Space3 => ‖k‖) ⁻¹' Ico s (2*s)
    · simp only [responseCalibrationIncident, indicator_of_mem hq, abs_mul, abs_div, abs_abs]
    · simp only [responseCalibrationIncident, indicator_of_notMem hq]
  have hB := hI.le.trans (responseCalibrationIncident_le c hs (abs_pos.mpr hr) mark q)
  let D := trialFourierScale^2 * ∫ y, ‖g y‖
  let M := (Real.sqrt (c.hbar * (2*s)) / |r|) * responseCalibrationMarkCost c s mark
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hM : 0 ≤ M := (abs_nonneg _).trans hB
  change ‖(coordinateOutputTaper s pair p : ℂ) * screenCoordinate d p a *
    trialWindowKernel g b p q *
      ((responseCalibrationChi s q * responseCalibrationIncident c s r mark q : ℝ) : ℂ)‖ ≤ _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (1 * 6 * D) * (1 * M) :=
      mul_le_mul
        (mul_le_mul (mul_le_mul hT (trial_screenCoordinate_norm_le d a p)
          (norm_nonneg _) zero_le_one) (trialWindowKernel_norm_le g b p q) (norm_nonneg _) (by norm_num))
        (mul_le_mul hX hB (abs_nonneg _) zero_le_one) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) hD)
    _ = _ := by simp only [one_mul, coordinateColumnBound, D, M]

private def coordinateWeightedColumn (c : Constants) (g : Space3 → ℝ)
    (r s : ℝ) (pair : Bool) (mark : Option Bool) (b : Space3) (f : Amp) (z : (Space3 × Component)) : Amp :=
  f z.1 z.2 • responseCalibrationLocalColumn c g r s pair mark b z.2 z.1

private def coordinateInputEnvelope (c : Constants) (g : Space3 → ℝ)
    (r s : ℝ) (mark : Option Bool) (f : Amp) (z : (Space3 × Component)) : ℝ :=
  coordinateColumnBound c g r s mark * ‖(responseCalibrationChi s z.1 : ℂ) * f z.1 z.2‖

private theorem coordinate_weighted_bound (c : Constants) (g : Space3 → ℝ)
    {r s : ℝ} (hr : r ≠ 0) (hs : 0 < s) (pair : Bool) (mark : Option Bool)
    (b : Space3) (f : Amp) (z : (Space3 × Component)) (p : Space3) (a : Component) :
    ‖coordinateWeightedColumn c g r s pair mark b f z p a‖ ≤ coordinateInputEnvelope c g r s mark f z := by
  by_cases hq : z.1 ∈ responseCalibrationBand s
  · have hχ : responseCalibrationChi s z.1 = 1 := indicator_of_mem hq _
    simp only [coordinateWeightedColumn, Pi.smul_apply, norm_smul,
      coordinateInputEnvelope, hχ, Complex.ofReal_one, one_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (coordinate_column_bound c g hr hs pair mark b z.2 a z.1 p)
      (norm_nonneg _)
  · simp only [coordinateWeightedColumn, Pi.smul_apply,
      coordinate_column_zero_input c g r s pair mark b z.2 a z.1 p hq, smul_zero, norm_zero]
    exact mul_nonneg (coordinate_columnBound_nonneg c g r hs mark) (norm_nonneg _)

private theorem coordinate_envelope_integrable (c : Constants) (g : Space3 → ℝ)
    (r s : ℝ) (mark : Option Bool) {f : Amp} (hf : Amplitude f) :
    Integrable (coordinateInputEnvelope c g r s mark f) modeMeasure := by
  have hD (d : Component) :
      Integrable (fun q => coordinateColumnBound c g r s mark *
        ‖(responseCalibrationChi s q : ℂ) * f q d‖) volume :=
    (responseCalibrationChi_integrable s (hf.1 d)).norm.const_mul _
  let W (d : Component) : Set (Space3 × Component) := Prod.snd ⁻¹' {d}
  have he (z : (Space3 × Component)) : coordinateInputEnvelope c g r s mark f z =
      ∑ d, (W d).indicator (fun w => coordinateColumnBound c g r s mark *
        ‖(responseCalibrationChi s w.1 : ℂ) * f w.1 d‖) z := by
    rw [Finset.sum_eq_single_of_mem z.2 (Finset.mem_univ _)]
    · simp [W, coordinateInputEnvelope]
    · intro d _ hd
      simp [W, Ne.symm hd]
  rw [funext he]
  refine integrable_finsetSum _ fun d _ => ?_
  rw [integrable_indicator_iff (measurable_snd (measurableSet_singleton d))]
  change Integrable _ (modeMeasure.restrict (Prod.snd ⁻¹' {d}))
  rw [modeMeasure, show Prod.snd ⁻¹' {d} = (univ : Set Space3) ×ˢ {d} by ext z; simp, ← Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  exact (hD d).mul_prod (integrable_const 1) |>.congr (ae_of_all _ fun _ => mul_one _)

private theorem coordinate_weighted_measurable (c : Constants) {g : Space3 → ℝ}
    (hg : Measurable g) (r s : ℝ) (pair : Bool) (mark : Option Bool)
    (b : Space3) {f : Amp} (hf : Amplitude f) (a : Component) :
    AEStronglyMeasurable (fun z : (Space3 × Component) × Space3 =>
      coordinateWeightedColumn c g r s pair mark b f z.1 z.2 a) (modeMeasure.prod volume) := by
  let W (d : Component) : Set ((Space3 × Component) × Space3) := (Prod.snd ∘ Prod.fst) ⁻¹' {d}
  let C (d : Component) (z : (Space3 × Component) × Space3) :=
    f z.1.1 d * responseCalibrationLocalColumn c g r s pair mark b d z.1.1 z.2 a
  have he (z : (Space3 × Component) × Space3) :
      coordinateWeightedColumn c g r s pair mark b f z.1 z.2 a =
        ∑ d, (W d).indicator (C d) z := by
    rw [Finset.sum_eq_single_of_mem z.1.2 (Finset.mem_univ _)]
    · simp [W, C, coordinateWeightedColumn, Pi.smul_apply, smul_eq_mul]
    · intro d _ hd
      simp [W, Ne.symm hd]
  rw [funext he]
  refine Finset.aestronglyMeasurable_fun_sum _ fun d _ => ?_
  have hm : AEStronglyMeasurable (fun z : (Space3 × Component) => f z.1 d) modeMeasure :=
    (hf.1 d).aestronglyMeasurable.comp_fst
  exact (hm.comp_fst.mul ((coordinate_column_measurable c hg r s pair mark b d a).comp
    (measurable_fst.fst.prodMk measurable_snd)).aestronglyMeasurable).indicator
    ((measurable_snd.comp measurable_fst) (measurableSet_singleton d))

private theorem coordinate_weighted_section (c : Constants) {g : Space3 → ℝ}
    (hg : Measurable g) {r s : ℝ} (hr : r ≠ 0) (hs : 0 < s) (pair : Bool) (mark : Option Bool)
    (b : Space3) {f : Amp} (hf : Amplitude f) (p : Space3) (a : Component) :
    Integrable (fun z => coordinateWeightedColumn c g r s pair mark b f z p a) modeMeasure := by
  let W (d : Component) : Set (Space3 × Component) := Prod.snd ⁻¹' {d}
  let C (d : Component) (z : (Space3 × Component)) :=
    f z.1 d * responseCalibrationLocalColumn c g r s pair mark b d z.1 p a
  have he (z : (Space3 × Component)) :
      coordinateWeightedColumn c g r s pair mark b f z p a =
        ∑ d, (W d).indicator (C d) z := by
    rw [Finset.sum_eq_single_of_mem z.2 (Finset.mem_univ _)]
    · simp [W, C, coordinateWeightedColumn, Pi.smul_apply, smul_eq_mul]
    · intro d _ hd
      simp [W, Ne.symm hd]
  apply (coordinate_envelope_integrable c g r s mark hf).mono' _ (ae_of_all _ fun z =>
    coordinate_weighted_bound c g hr hs pair mark b f z p a)
  rw [funext he]
  refine Finset.aestronglyMeasurable_fun_sum _ fun d _ => ?_
  exact ((hf.1 d).aestronglyMeasurable.comp_fst.mul
    ((coordinate_column_measurable c hg r s pair mark b d a).comp
      (measurable_fst.prodMk measurable_const)).aestronglyMeasurable).indicator
    (measurable_snd (measurableSet_singleton d))

private theorem coordinate_dividedLeg_modeIntegral (c : Constants) {g : Space3 → ℝ}
    (hg : Measurable g) {r s : ℝ} (hr : r ≠ 0) (hs : 0 < s) (pair : Bool) (mark : Option Bool)
    (b : Space3) {f : Amp} (hf : Amplitude f) (p : Space3) (a : Component) :
    responseCalibrationDividedLeg c g s r mark pair b f p a =
      ∫ z, coordinateWeightedColumn c g r s pair mark b f z p a ∂modeMeasure := by
  rw [responseCalibration_dividedLeg_eq_localColumn, modeMeasure,
    integral_prod_symm _ (coordinate_weighted_section c hg hr hs pair mark b hf p a)]
  rw [integral_count]
  exact Finset.sum_congr rfl fun d _ => integral_congr_ae (ae_of_all _ fun q => by
    simp only [coordinateWeightedColumn, Pi.smul_apply, smul_eq_mul, mul_comm])

end QG.Scalar.Fields
