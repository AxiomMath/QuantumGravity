import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveCombined
import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand

/-! The literal divided annular columns have uniformly summable squared norms. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering
open private responseCalibrationChi_mem responseCalibrationChi_measurable calibration_normAmp_sq
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay cis_add_delay measurable_cis_delay
  from QG.Scalar.Scattering.Delay.DelayPairPosition

def responseCalibrationBand (s : ℝ) : Set Space3 :=
  (fun p : Space3 => ‖p‖) ⁻¹' Ico s (2*s)

/-- The pair taper is an output multiplier. The incident energy, sign and
divisor all occur before the original translated window. -/
def responseCalibrationDividedLeg (c : Constants) (g : Space3 → ℝ)
    (s r : ℝ) (mark : Option Bool) (pair : Bool) (b : Space3) (f : Amp) : Amp :=
  let χ := responseCalibrationChi s
  let θ := if pair then responseCalibrationPairTaper s else χ
  trialLocalizedWave g χ θ b (weightedAmp f (responseCalibrationIncident c s r mark))

theorem responseCalibration_dividedLeg_valid (c : Constants) {g : Space3 → ℝ}
    (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (mark : Option Bool) (pair : Bool)
    (b : Space3) {f : Amp} (hf : Amplitude f) :
    Amplitude (responseCalibrationDividedLeg c g s r mark pair b f) := by
  have hI := (calibration_weight_bound hf (responseCalibrationIncident_measurable c s r mark)
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le)
      (responseCalibrationMarkCost_nonneg c hs.le mark))
    (responseCalibrationIncident_le c hs hr mark)).1
  have hL := (responseCalibration_localize_bound hg hG hgi b s hI).1
  cases pair with
  | false => exact hL
  | true =>
    change Amplitude (trialLocalizedWave g (responseCalibrationChi s) (responseCalibrationPairTaper s)
      b (weightedAmp f (responseCalibrationIncident c s r mark)))
    rw [responseCalibration_localize_pair_eq]
    exact (calibration_weight_bound hL (responseCalibrationPairTaper_measurable s)
      (Real.sqrt_nonneg _) (responseCalibrationPairTaper_le hs)).1

/-- The actual shift of a one-particle Fourier amplitude. -/
def responseCalibrationTranslate (b : Space3) (f : Amp) : Amp :=
  fun k a => cis ⟪b,k⟫_ℝ * f k a

theorem responseCalibration_translate_valid (b : Space3) {f : Amp} (hf : Amplitude f) :
    Amplitude (responseCalibrationTranslate b f) := by
  refine ⟨fun a => (hf.1 a).mono ?_ ?_, hf.2.mono fun k h => screen_smul _ h⟩
  · exact ((measurable_cis_delay (by fun_prop : Measurable fun k : Space3 => ⟪b,k⟫_ℝ)).aestronglyMeasurable.mul
      (hf.1 a).aestronglyMeasurable)
  · exact ae_of_all _ fun k => by simp [responseCalibrationTranslate, norm_cis_delay]

theorem responseCalibration_translate_support {U : Set Space3} (b : Space3)
    (f : QG.Scalar.Laboratory.faceOneBodyBand U) :
    ∀ᵐ k ∂volume, k ∉ U → responseCalibrationTranslate b (frameRep f) k = 0 :=
  (QG.Scalar.Laboratory.faceOneBodyBand_support f).mono fun k hk h => by
    funext d
    simp [responseCalibrationTranslate, hk h]

theorem responseCalibration_translate_pair (b : Space3) (f h : Amp) :
    pairAmp (responseCalibrationTranslate b f) (responseCalibrationTranslate b h) = pairAmp f h := by
  unfold pairAmp
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl fun a _ => ?_
  have hp : conj (cis ⟪b,k⟫_ℝ) * cis ⟪b,k⟫_ℝ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cis_delay]
    norm_num
  simp only [responseCalibrationTranslate, map_mul]
  calc
    _ = (conj (cis ⟪b,k⟫_ℝ) * cis ⟪b,k⟫_ℝ) * (conj (f k a) * h k a) := by ring
    _ = _ := by rw [hp, one_mul]

theorem responseCalibration_translate_norm (b : Space3) (f : Amp) :
    normAmp (responseCalibrationTranslate b f) = normAmp f := by
  rw [normAmp, responseCalibration_translate_pair, normAmp]

theorem responseCalibration_dividedLeg_translate (c : Constants) (g : Space3 → ℝ)
    (s r : ℝ) (mark : Option Bool) (pair : Bool) (b : Space3) (f : Amp) :
    responseCalibrationTranslate b
        (responseCalibrationDividedLeg c g s r mark pair b (responseCalibrationTranslate (-b) f)) =
      responseCalibrationDividedLeg c g s r mark pair 0 f := by
  let χ := responseCalibrationChi s
  let θ := if pair then responseCalibrationPairTaper s else χ
  let w := responseCalibrationIncident c s r mark
  funext p a
  change cis ⟪b,p⟫_ℝ * trialLocalizedWave g χ θ b
    (weightedAmp (responseCalibrationTranslate (-b) f) w) p a =
    trialLocalizedWave g χ θ 0 (weightedAmp f w) p a
  rw [trialLocalizedWave_center, ← trialLocalGramLeg_eq]
  apply Finset.sum_congr rfl
  intro d _
  apply integral_congr_ae
  refine ae_of_all _ fun k => congrArg (trialLocalizedColumn g χ θ a d p k * ·) ?_
  simp only [weightedAmp, responseCalibrationTranslate, Pi.smul_apply, Complex.real_smul, inner_neg_left]
  have hp : cis ⟪b,k⟫_ℝ * cis (-⟪b,k⟫_ℝ) = 1 := by
    rw [← cis_add_delay, add_neg_cancel]
    simp [cis]
  calc
    _ = (cis ⟪b,k⟫_ℝ * cis (-⟪b,k⟫_ℝ)) * ((w k : ℂ) * f k d) := by ring
    _ = _ := by rw [hp, one_mul]

theorem responseCalibration_dividedLeg_scale (c : Constants) (g : Space3 → ℝ)
    (s r : ℝ) (mark : Option Bool) (pair : Bool) (b : Space3) (f : Amp) :
    responseCalibrationDividedLeg c g s r mark pair b f =
      ((r⁻¹ : ℝ) : ℂ) • responseCalibrationDividedLeg c g s 1 mark pair b f := by
  let χ := responseCalibrationChi s
  let θ := if pair then responseCalibrationPairTaper s else χ
  have hI (k : Space3) : responseCalibrationIncident c s r mark k =
      r⁻¹ * responseCalibrationIncident c s 1 mark k := by
    by_cases hk : ‖k‖ ∈ Ico s (2*s)
    · simp [responseCalibrationIncident, hk, div_eq_mul_inv]; ring
    · simp [responseCalibrationIncident, hk]
  funext p a
  change trialLocalizedWave g χ θ b (weightedAmp f (responseCalibrationIncident c s r mark)) p a =
    (r⁻¹ : ℝ) * trialLocalizedWave g χ θ b (weightedAmp f (responseCalibrationIncident c s 1 mark)) p a
  simp only [trialLocalizedWave, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_left_comm ((r⁻¹ : ℝ) : ℂ), ← integral_const_mul ((r⁻¹ : ℝ) : ℂ)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, hI k, Complex.ofReal_mul]
  ring

theorem responseCalibration_dividedLeg_norm_scale (c : Constants) {g : Space3 → ℝ}
    (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (mark : Option Bool) (pair : Bool)
    (b : Space3) {f : Amp} (hf : Amplitude f) :
    r * normAmp (responseCalibrationDividedLeg c g s r mark pair b f) =
      normAmp (responseCalibrationDividedLeg c g s 1 mark pair b f) := by
  have hA := responseCalibration_dividedLeg_valid c hg hG hgi hs one_pos mark pair b hf
  rw [responseCalibration_dividedLeg_scale, ← ampLp_norm (amplitude_smul _ hA), ampLp_smul _ hA,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ampLp_norm hA,
    ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private theorem ambient_norm_sq (v : RealFrameAmbient) :
    ‖v‖^2 = ∑ a : Component, ∫ k : Space3, ‖frameRep v k a‖^2 := by
  have hi (a : Component) : Integrable (fun k : Space3 => ‖v k a‖^2) :=
    ((PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp
      (v : RealFrameAmbient)).integrable_norm_pow (by decide)
  have h : ⟪v,v⟫_ℂ = ((∑ a : Component, ∫ k : Space3, ‖frameRep v k a‖^2 : ℝ) : ℂ) := by
    rw [L2.inner_def, Complex.ofReal_sum]
    simp only [PiLp.inner_apply, RCLike.inner_apply', Complex.conj_mul', frameRep, ← Complex.ofReal_pow]
    rw [integral_finsetSum _ (fun a _ => (hi a).ofReal)]
    simp only [integral_complex_ofReal]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, h]
  rfl

private theorem raw_row_read {F : Amp} (hF : ∀ d, MemLp (fun k => F k d) 2 volume)
    (v : RealFrameAmbient) :
    let hpack : MemLp (packFrame F) 2 volume :=
      (EuclideanSpace.equiv Component ℂ).symm.toContinuousLinearMap.comp_memLp' (MemLp.of_eval hF)
    ⟪hpack.toLp (packFrame F), v⟫_ℂ = ∑ d, ∫ k, conj (F k d) * frameRep v k d := by
  intro hpack
  rw [L2.inner_def]
  calc
    _ = ∫ k, ∑ d, conj (F k d) * frameRep v k d := by
      apply integral_congr_ae
      filter_upwards [hpack.coeFn_toLp] with k hk
      rw [hk]
      simp only [PiLp.inner_apply, RCLike.inner_apply', packFrame, frameRep]
    _ = _ := by
      apply integral_finsetSum
      intro d _
      have hv := (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) d).comp_memLp (v : RealFrameAmbient)
      have hc : MemLp (fun k => conj (F k d)) 2 volume :=
        (hF d).mono (Complex.continuous_conj.comp_aestronglyMeasurable (hF d).aestronglyMeasurable)
          (ae_of_all _ fun _ => (Complex.norm_conj _).le)
      exact hc.integrable_mul hv

set_option maxHeartbeats 400000 in
/-- Squared Hilbert–Schmidt summability for the actual centered divided leg
on any orthonormal family of physical annular amplitudes. -/
theorem responseCalibration_dividedLeg_sq_summable (c : Constants) {g : Space3 → ℝ}
    (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (mark : Option Bool) (pair : Bool)
    {ι : Type*} (e : ι → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand s))
    (he : Orthonormal ℂ e) :
    Summable (fun i => normAmp (responseCalibrationDividedLeg c g s r mark pair 0 (frameRep (e i)))^2) := by
  classical
  let D := Metric.closedBall (0 : Space3) (2*s)
  let χ := responseCalibrationChi s
  let θ := if pair then responseCalibrationPairTaper s else χ
  let w := responseCalibrationIncident c s r mark
  let K (p : Space3) (a : Component) : Amp := fun k d =>
    conj (trialLocalizedColumn g χ θ a d p k * (w k : ℂ))
  let C := (6 * trialFourierScale^2 * ∫ y, ‖g y‖) *
    ((Real.sqrt (c.hbar * (2*s)) / r) * responseCalibrationMarkCost c s mark)
  have hD : MeasurableSet D := measurableSet_closedBall
  have hDfin : (volume : Measure Space3) D ≠ ⊤ := measure_closedBall_lt_top.ne
  have hχ : ∀ k, χ k ∈ Icc 0 1 := responseCalibrationChi_mem _
  have hθ : ∀ k, θ k ∈ Icc 0 1 := by
    intro k
    cases pair with
    | false => exact hχ k
    | true =>
      change responseCalibrationPairTaper s k ∈ Icc 0 1
      by_cases hk : k ∈ (fun p : Space3 => ‖p‖) ⁻¹' Ico s (2*s)
      · rw [responseCalibrationPairTaper, indicator_of_mem hk]
        exact ⟨le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _)), min_le_left _ _⟩
      · rw [responseCalibrationPairTaper, indicator_of_notMem hk]
        exact ⟨le_rfl, zero_le_one⟩
  have hθm : Measurable θ := by
    cases pair with
    | false => exact responseCalibrationChi_measurable _
    | true => exact responseCalibrationPairTaper_measurable _
  have hχ₀ {k : Space3} (hk : k ∉ D) : χ k = 0 := by
    apply indicator_of_notMem
    exact fun h => hk (mem_closedBall_zero_iff.mpr h.2.le)
  have hθ₀ {p : Space3} (hp : p ∉ D) : θ p = 0 := by
    cases pair with
    | false => exact hχ₀ hp
    | true =>
      apply indicator_of_notMem
      exact fun h => hp (mem_closedBall_zero_iff.mpr h.2.le)
  have hK0 (p : Space3) (a d : Component) {k : Space3} (hk : k ∉ D) : K p a k d = 0 := by
    simp [K, trialLocalizedColumn_input_support _ _ _ _ _ (hχ₀ hk)]
  have hKbound (p k : Space3) (a d : Component) : ‖K p a k d‖ ≤ C := by
    dsimp only [K]
    rw [Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (trialLocalizedColumn_norm_le g hχ hθ d a p k)
      (responseCalibrationIncident_le c hs hr mark k) (abs_nonneg _) (by positivity)
  have hMem (p : Space3) (a d : Component) : MemLp (fun k => K p a k d) 2 volume := by
    have hm := Complex.continuous_conj.measurable.comp
      (((trialLocalizedColumn_measurable hg (responseCalibrationChi_measurable s) hθm a d).comp
        ((measurable_const (a := p)).prodMk measurable_id)).mul
        (Complex.continuous_ofReal.measurable.comp (responseCalibrationIncident_measurable c s r mark)))
    have hS : HasCompactSupport (fun k => K p a k d) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) (2*s)) fun k hk =>
        not_not.mp (fun h => hk (hK0 p a d h))
    exact hS.memLp_of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun k => hKbound p k a d)
  let hPack (p : Space3) (a : Component) : MemLp (packFrame (K p a)) 2 volume :=
    (EuclideanSpace.equiv Component ℂ).symm.toContinuousLinearMap.comp_memLp' (MemLp.of_eval (hMem p a))
  let row (p : Space3) (a : Component) : RealFrameAmbient := (hPack p a).toLp _
  let A (i : ι) := responseCalibrationDividedLeg c g s r mark pair 0 (frameRep (e i))
  have hA (i : ι) := responseCalibration_dividedLeg_valid c hg hG hgi hs hr mark pair 0
    (QG.Scalar.Laboratory.faceOneBodyBand_valid (e i))
  have hread (i : ι) (p : Space3) (a : Component) :
      ⟪row p a, (e i : RealFrameAmbient)⟫_ℂ = A i p a := by
    rw [show row p a = (hPack p a).toLp (packFrame (K p a)) from rfl,
      raw_row_read (hMem p a)]
    change _ = trialLocalizedWave g χ θ 0 (weightedAmp (frameRep (e i)) w) p a
    rw [← trialLocalGramLeg_eq]
    apply Finset.sum_congr rfl
    intro d _
    apply integral_congr_ae
    exact ae_of_all _ fun k => by simp only [K, Complex.conj_conj, weightedAmp, Pi.smul_apply,
      Complex.real_smul, mul_assoc]
  let B := (Fintype.card Component : ℝ) * ((volume : Measure Space3) D).toReal * C^2
  have hMajor : Integrable (D.indicator (fun _ => C^2)) volume :=
    (integrableOn_const hDfin).integrable_indicator hD
  have hRow (p : Space3) (a : Component) : ‖row p a‖^2 ≤ B := by
    rw [ambient_norm_sq]
    have hRep : frameRep (row p a) =ᵐ[volume] K p a := by
      filter_upwards [(hPack p a).coeFn_toLp] with k hk
      exact congrArg WithLp.ofLp hk
    calc
      _ ≤ ∑ _d : Component, ∫ k, D.indicator (fun _ => C^2) k := by
        apply Finset.sum_le_sum
        intro d _
        have hi := (hMem p a d).integrable_norm_pow (by decide)
        rw [integral_congr_ae (hRep.mono fun k hk => by rw [hk])]
        refine integral_mono hi hMajor (fun k => ?_)
        by_cases hk : k ∈ D
        · rw [indicator_of_mem hk]
          exact pow_le_pow_left₀ (norm_nonneg _) (hKbound p k a d) 2
        · simp [indicator_of_notMem hk, hK0 p a d hk]
      _ = B := by
        rw [integral_indicator_const _ hD, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        simp only [measureReal_def, smul_eq_mul, B, mul_assoc]
  have hoe : Orthonormal ℂ (fun i => (e i : RealFrameAmbient)) := he
  have hA0 (i : ι) (p : Space3) (a : Component) (hp : p ∉ D) : A i p a = 0 := by
    change trialLocalizedWave g χ θ 0 (weightedAmp (frameRep (e i)) w) p a = 0
    simp [trialLocalizedWave, hθ₀ hp]
  refine summable_of_sum_le (fun _ => sq_nonneg _) (c := (Fintype.card Component : ℝ) *
    ((volume : Measure Space3) D).toReal * B) (fun S => ?_)
  simp_rw [calibration_normAmp_sq (hA _)]
  rw [Finset.sum_comm]
  have hMB : Integrable (D.indicator (fun _ => B)) volume :=
    (integrableOn_const hDfin).integrable_indicator hD
  calc
    _ ≤ ∑ _a : Component, ∫ p, D.indicator (fun _ => B) p := by
      apply Finset.sum_le_sum
      intro a _
      have hInt (i : ι) := ((hA i).1 a).integrable_norm_pow (by decide : 2 ≠ 0)
      rw [← integral_finsetSum _ (fun i _ => hInt i)]
      refine integral_mono (integrable_finsetSum _ (fun i _ => hInt i)) hMB (fun p => ?_)
      change (∑ i ∈ S, ‖A i p a‖^2) ≤ D.indicator (fun _ => B) p
      by_cases hp : p ∈ D
      · rw [indicator_of_mem hp]
        calc
          _ = ∑ i ∈ S, ‖⟪(e i : RealFrameAmbient), row p a⟫_ℂ‖^2 :=
            Finset.sum_congr rfl fun i _ => by rw [← hread, norm_inner_symm]
          _ ≤ _ := (hoe.sum_inner_products_le (row p a)).trans (hRow p a)
      · simp [indicator_of_notMem hp, hA0 _ p a hp]
    _ = _ := by
      rw [integral_indicator_const _ hD, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp only [measureReal_def, smul_eq_mul, mul_assoc]

end QG.Scalar.Fields
