import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveBound
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalGram
import QG.Boson.AmpSpace

/-! The localized inner pair and divided incident legs in the five-leg value. -/

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering
open private trialLp_norm_sq from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialColumnHilbert

private theorem calibration_normAmp_sq {f : Amp} (hf : Amplitude f) :
    normAmp f ^ 2 = ∑ a : Component, ∫ k, ‖f k a‖ ^ 2 := by
  have hInt : (pairAmp f f).re = ∑ a : Component, ∫ k, ‖f k a‖ ^ 2 := by
    change RCLike.re (∫ k, ∑ a : Component, conj (f k a) * f k a) = _
    rw [← integral_re (amplitude_integrable hf hf)]
    simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.ofReal_re]
    exact integral_finsetSum _ fun a _ => (hf.1 a).integrable_norm_pow (by decide)
  rw [normAmp, hInt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]

theorem calibration_weight_bound {f : Amp} (hf : Amplitude f) {w : Space3 → ℝ}
    (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k, |w k| ≤ B) :
    Amplitude (weightedAmp f w) ∧ normAmp (weightedAmp f w) ≤ B * normAmp f := by
  have hv : Amplitude (weightedAmp f w) := by
    refine ⟨fun a => ?_, hf.2.mono fun k hk => screen_smul (w k : ℂ) hk⟩
    refine ((hf.1 a).const_smul (B : ℂ)).mono
      (hw.aestronglyMeasurable.smul (hf.1 a).aestronglyMeasurable) (.of_forall fun k => ?_)
    change ‖w k • f k a‖ ≤ ‖(B : ℂ) • f k a‖
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)
  refine ⟨hv, ?_⟩
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hB (Real.sqrt_nonneg _))
  change normAmp (weightedAmp f w) ^ 2 ≤ (B * normAmp f) ^ 2
  rw [mul_pow, calibration_normAmp_sq hv, calibration_normAmp_sq hf, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [← integral_const_mul]
  refine integral_mono ((hv.1 a).integrable_norm_pow (by decide))
    (((hf.1 a).integrable_norm_pow (by decide)).const_mul _) (fun k => ?_)
  change ‖w k • f k a‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbound k) 2) (sq_nonneg _)

/-- The physical screen acts through the localization kernel on the half-open dyadic
annulus. -/
def responseCalibrationChi (s : ℝ) : Space3 → ℝ :=
  ((fun k : Space3 => ‖k‖) ⁻¹' Ico s (2*s)).indicator (fun _ => 1)

private theorem responseCalibrationChi_measurable (s : ℝ) : Measurable (responseCalibrationChi s) :=
  measurable_const.indicator (measurableSet_Ico.preimage measurable_norm)

private theorem responseCalibrationChi_mem (s : ℝ) (k : Space3) :
    responseCalibrationChi s k ∈ Icc 0 1 := by
  by_cases hk : ‖k‖ ∈ Ico s (2*s) <;> simp [responseCalibrationChi, hk]

private theorem responseCalibrationChi_integrable (s : ℝ)
    {v : Space3 → ℂ} (hv : MemLp v 2 volume) :
    Integrable (fun k => (responseCalibrationChi s k : ℂ) * v k) := by
  let A := ((fun k : Space3 => ‖k‖) ⁻¹' Ico s (2*s))
  have hA : MeasurableSet A := measurableSet_Ico.preimage measurable_norm
  have hsub : A ⊆ Metric.closedBall (0 : Space3) (2*s) :=
    fun _ hk => mem_closedBall_zero_iff.mpr hk.2.le
  have : IsFiniteMeasure ((volume : Measure Space3).restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt measure_closedBall_lt_top⟩
  have hi : IntegrableOn v A := (hv.restrict A).integrable (by norm_num)
  convert hi.integrable_indicator hA using 1
  funext k
  change (↑(A.indicator (fun _ => (1 : ℝ)) k) : ℂ) * v k = A.indicator v k
  by_cases hk : k ∈ A <;> simp [hk]

theorem responseCalibration_localize_bound
    {g : Space3 → ℝ} (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1) (hgi : Integrable g)
    (b : Space3) (s : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (trialLocalizedWave g (responseCalibrationChi s) (responseCalibrationChi s) b f) ∧
      normAmp (trialLocalizedWave g (responseCalibrationChi s) (responseCalibrationChi s) b f) ≤
        normAmp f := by
  let χ := responseCalibrationChi s
  let v : TrialColumnSpace := fun d => (hf.1 d).toLp (fun k => f k d)
  let w := trialLocalHilbert hg hG (responseCalibrationChi_measurable s)
    (responseCalibrationChi_mem s) (responseCalibrationChi_measurable s)
    (responseCalibrationChi_mem s) b v
  let l := trialLocalizedWave g χ χ b f
  have hRep (a : Component) : (fun p => w a p) =ᵐ[volume] fun p => l p a := by
    filter_upwards [trialLocalHilbert_ae hg hG (responseCalibrationChi_measurable s)
      (responseCalibrationChi_mem s) (responseCalibrationChi_measurable s)
      (responseCalibrationChi_mem s) b hgi v
      (fun d => responseCalibrationChi_integrable s (Lp.memLp (v d)))] with p hp
    rw [hp a]
    unfold l trialLocalizedWave
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    apply integral_congr_ae
    filter_upwards [(hf.1 d).coeFn_toLp] with k hk
    change v d k = f k d at hk
    rw [hk]
  have hl : Amplitude l := ⟨fun a => (memLp_congr_ae (hRep a)).mp (Lp.memLp (w a)),
    .of_forall (trialLocalizedWave_screen g χ χ b f)⟩
  refine ⟨hl, ?_⟩
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
  change normAmp l ^ 2 ≤ normAmp f ^ 2
  rw [calibration_normAmp_sq hl, calibration_normAmp_sq hf]
  have hmeasure {m : Amp} (a : Component) {y : Lp ℂ 2 (volume : Measure Space3)}
      (hy : (fun p => y p) =ᵐ[volume] fun p => m p a) : (∫ p, ‖m p a‖ ^ 2) = ‖y‖ ^ 2 := by
    rw [trialLp_norm_sq]
    apply integral_congr_ae
    filter_upwards [hy] with p hp
    rw [hp]
  simp_rw [hmeasure _ (hRep _), hmeasure _ ((hf.1 _).coeFn_toLp)]
  exact trialLocalHilbert_norm_sq hg hG (responseCalibrationChi_measurable s)
    (responseCalibrationChi_mem s) (responseCalibrationChi_measurable s)
    (responseCalibrationChi_mem s) b v

/-- The annular restriction of the $T_0$ where the annulus belongs to $\Pi$. -/
def responseCalibrationPairTaper (s : ℝ) : Space3 → ℝ :=
  ((fun k : Space3 => ‖k‖) ⁻¹' Ico s (2*s)).indicator
    (fun k => min 1 (Real.sqrt ‖k‖)⁻¹)

theorem responseCalibrationPairTaper_measurable (s : ℝ) :
    Measurable (responseCalibrationPairTaper s) :=
  (measurable_const.min ((Real.continuous_sqrt.measurable.comp measurable_norm).inv)).indicator
    (measurableSet_Ico.preimage measurable_norm)

theorem responseCalibrationPairTaper_le {s : ℝ} (hs : 0 < s) (k : Space3) :
    |responseCalibrationPairTaper s k| ≤ Real.sqrt (min 1 s⁻¹) := by
  by_cases hk : k ∈ (fun p : Space3 => ‖p‖) ⁻¹' Ico s (2*s)
  · rw [responseCalibrationPairTaper, indicator_of_mem hk,
      abs_of_nonneg (le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _))),
      show Real.sqrt (min 1 s⁻¹) = min 1 (Real.sqrt s)⁻¹ by
        rw [Monotone.map_min Real.sqrt_monotone, Real.sqrt_one, Real.sqrt_inv]]
    exact min_le_min_left _ ((inv_le_inv₀ (Real.sqrt_pos.mpr (hs.trans_le hk.1)) (Real.sqrt_pos.mpr hs)).mpr
      (Real.sqrt_le_sqrt hk.1))
  · rw [responseCalibrationPairTaper, indicator_of_notMem hk, abs_zero]
    exact Real.sqrt_nonneg _

/-- On the annulus the localization with output $T_0\chi_s$ is the Fourier
localization with $\chi_s$ on both sides followed by its output taper. -/
theorem responseCalibration_localize_pair_eq (g : Space3 → ℝ) (b : Space3) (s : ℝ) (f : Amp) :
    trialLocalizedWave g (responseCalibrationChi s) (responseCalibrationPairTaper s) b f =
      weightedAmp (trialLocalizedWave g (responseCalibrationChi s) (responseCalibrationChi s) b f)
        (responseCalibrationPairTaper s) := by
  have ht (p : Space3) : responseCalibrationPairTaper s p * responseCalibrationChi s p =
      responseCalibrationPairTaper s p := by
    by_cases hp : ‖p‖ ∈ Ico s (2*s) <;>
      simp [responseCalibrationPairTaper, responseCalibrationChi, hp]
  funext p a
  simp only [trialLocalizedWave, weightedAmp, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ht]

/-- A missing insertion has factor one. On an outgoing leg use plus unit
energy, and on an incoming leg use minus unit energy. -/
def responseCalibrationEnergyMark (c : Constants) (mark : Option Bool) (k : Space3) : ℝ :=
  match mark with
  | none => 1
  | some true => c.hbar * ‖k‖
  | some false => -(c.hbar * ‖k‖)

/-- The exact divided square-root factor and signed unit-energy insertion,
on the incident annulus before the position localizer. -/
def responseCalibrationIncident (c : Constants) (s r : ℝ) (mark : Option Bool) : Space3 → ℝ :=
  ((fun k : Space3 => ‖k‖) ⁻¹' Ico s (2*s)).indicator
    (fun k => (Real.sqrt (c.hbar * ‖k‖) / r) * responseCalibrationEnergyMark c mark k)

def responseCalibrationMarkCost (c : Constants) (s : ℝ) (mark : Option Bool) : ℝ :=
  if mark.isSome then c.hbar * (2*s) else 1

theorem responseCalibrationMarkCost_nonneg (c : Constants) {s : ℝ}
    (hs : 0 ≤ s) (mark : Option Bool) : 0 ≤ responseCalibrationMarkCost c s mark := by
  have hc := c.quantum.le
  unfold responseCalibrationMarkCost
  split <;> positivity

theorem responseCalibrationIncident_measurable (c : Constants) (s r : ℝ)
    (mark : Option Bool) : Measurable (responseCalibrationIncident c s r mark) := by
  have he : Measurable (fun k : Space3 => c.hbar * ‖k‖) := measurable_norm.const_mul _
  have hm : Measurable (responseCalibrationEnergyMark c mark) := by
    rcases mark with _ | (_ | _)
    · exact measurable_const
    · exact he.neg
    · exact he
  exact (((Real.continuous_sqrt.measurable.comp he).div_const r).mul hm).indicator
    (measurableSet_Ico.preimage measurable_norm)

theorem responseCalibrationIncident_le (c : Constants) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (mark : Option Bool) (k : Space3) :
    |responseCalibrationIncident c s r mark k| ≤
      (Real.sqrt (c.hbar * (2*s)) / r) * responseCalibrationMarkCost c s mark := by
  have hc := c.quantum.le
  by_cases hk : k ∈ (fun p : Space3 => ‖p‖) ⁻¹' Ico s (2*s)
  · rw [responseCalibrationIncident, indicator_of_mem hk, abs_mul,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le)]
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left hk.2.le hc)) hr.le
    · rcases mark with _ | (_ | _)
      · simp [responseCalibrationEnergyMark, responseCalibrationMarkCost]
      · simpa [responseCalibrationEnergyMark, responseCalibrationMarkCost,
          abs_of_nonneg (mul_nonneg hc (norm_nonneg k))] using mul_le_mul_of_nonneg_left hk.2.le hc
      · simpa [responseCalibrationEnergyMark, responseCalibrationMarkCost,
          abs_of_nonneg (mul_nonneg hc (norm_nonneg k))] using mul_le_mul_of_nonneg_left hk.2.le hc
    · exact abs_nonneg _
    · exact div_nonneg (Real.sqrt_nonneg _) hr.le
  · rw [responseCalibrationIncident, indicator_of_notMem hk, abs_zero]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le)
      (responseCalibrationMarkCost_nonneg c hs.le mark)

end QG.Scalar.Fields
