import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCanonicalCarrier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The inverse series on a fixed phase section as one absolutely
convergent integral, with derivatives at the physical frequency. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 900000

abbrev PhaseFrequency := ℤ × Space3

def phaseFrequencyMeasure : Measure PhaseFrequency :=
  Measure.count.prod volume

def phaseFrequency (Q : ℝ) (p : PhaseFrequency) : Space3 :=
  shiftedFrequency Q p.1 p.2

def phaseModeDerivative (Q : ℝ) (i : Axis) (f : ModeDensity) : ModeDensity :=
  fun l k => auxModeMultiplier Q i l k * f l k

theorem phaseFrequency_measurable (Q : ℝ) : Measurable (phaseFrequency Q) := by
  apply measurable_from_prod_countable_right
  intro l
  exact (show Continuous (fun k : Space3 => shiftedFrequency Q l k) by unfold shiftedFrequency; fun_prop).measurable

theorem phaseModeDerivative_measurable (Q : ℝ) (i : Axis) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (l : ℤ) : Measurable (phaseModeDerivative Q i f l) := by
  refine (show Measurable (auxModeMultiplier Q i l) from ?_).mul (hf l)
  unfold auxModeMultiplier
  fun_prop

theorem modeIntegrable_phaseFrequency {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    {s : ℕ} (h : modeSourceNorm s 1 f < ∞) :
    Integrable (fun p : PhaseFrequency => weightedMode s f p.1 p.2) phaseFrequencyMeasure := by
  have hm : Measurable (fun p : PhaseFrequency => weightedMode s f p.1 p.2) := by
    apply measurable_from_prod_countable_right
    intro l
    exact ((Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable).mul (hf l)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, phaseFrequencyMeasure,
    lintegral_prod _ hm.enorm.aemeasurable, lintegral_count]
  simpa only [modeSourceNorm, eLpNorm_one_eq_lintegral_enorm (weightedMode_measurable (hf _).aestronglyMeasurable)] using h

theorem phaseFrequency_norm_le (Q : ℝ) (p : PhaseFrequency) :
    ‖phaseFrequency Q p‖ ≤ (1 + |Q|) * auxModeWeight 1 p.1 p.2 := by
  have hbase (a : ℝ) : 1 ≤ Real.sqrt (1 + a^2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + a^2 by linarith [sq_nonneg a])
  have habs (a : ℝ) : |a| ≤ Real.sqrt (1 + a^2) := by
    have hh : a^2 ≤ 1 + a^2 := by linarith
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hh
  rw [auxModeWeight, pow_one]
  let A := Real.sqrt (1 + (p.1 : ℝ)^2)
  let B := ScalarModel.bracket p.2
  have hA : 1 ≤ A := hbase _
  have hB : 1 ≤ B := hbase _
  have hk : ‖p.2‖ ≤ B := by simpa only [B, ScalarModel.bracket, abs_norm] using habs ‖p.2‖
  have hl : |(p.1 : ℝ)| ≤ A := habs _
  have hAxis : ‖axis (2 : Axis)‖ ≤ 1 := by simp [axis]
  calc
    ‖phaseFrequency Q p‖ ≤ ‖p.2‖ + |Q| * |(p.1 : ℝ)| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add_right (mul_le_of_le_one_right (mul_nonneg (abs_nonneg Q) (abs_nonneg (p.1 : ℝ))) hAxis) _
    _ ≤ B + |Q| * A := add_le_add hk (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    _ ≤ A * B + |Q| * (A * B) := add_le_add
      (le_mul_of_one_le_left (by positivity) hA)
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hB) (abs_nonneg _))
    _ = (1 + |Q|) * (A * B) := by ring

theorem phaseFrequency_firstMoment {f : ModeDensity} (Q : ℝ) (hf : ∀ l, Measurable (f l))
    (h : modeSourceNorm 1 1 f < ∞) :
    Integrable (fun p : PhaseFrequency => ‖phaseFrequency Q p‖ * ‖f p.1 p.2‖) phaseFrequencyMeasure := by
  have hm : Measurable (fun p : PhaseFrequency => f p.1 p.2) := measurable_from_prod_countable_right hf
  refine ((modeIntegrable_phaseFrequency hf h).norm.const_mul (1 + |Q|)).mono'
    ((phaseFrequency_measurable Q).norm.mul hm.norm).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_weightedMode, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phaseFrequency_norm_le Q p) (norm_nonneg _)

private def phaseIntegrand (Q t : ℝ) (f : ModeDensity) (x : Space3) (p : PhaseFrequency) : ℂ :=
  cis ((p.1 : ℝ) * t + ⟪phaseFrequency Q p, x⟫_ℝ) * f p.1 p.2

private theorem phaseIntegrand_measurable (Q t : ℝ) (f : ModeDensity)
    (hf : ∀ l, Measurable (f l)) (x : Space3) : Measurable (phaseIntegrand Q t f x) := by
  apply measurable_from_prod_countable_right
  intro l
  exact (show Continuous (fun k : Space3 => cis ((l : ℝ) * t + ⟪shiftedFrequency Q l k, x⟫_ℝ))
    by unfold cis shiftedFrequency; fun_prop).measurable.mul (hf l)

private theorem norm_phaseIntegrand (Q t : ℝ) (f : ModeDensity) (x : Space3) (p : PhaseFrequency) :
    ‖phaseIntegrand Q t f x p‖ = ‖f p.1 p.2‖ := by
  simp only [phaseIntegrand, cis, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem phaseIntegrand_integrable {f : ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ l, Measurable (f l))
    (h : Integrable (fun p : PhaseFrequency => f p.1 p.2) phaseFrequencyMeasure) :
    Integrable (phaseIntegrand Q t f x) phaseFrequencyMeasure :=
  h.norm.mono' (phaseIntegrand_measurable Q t f hf x).aestronglyMeasurable
    (.of_forall fun p => (norm_phaseIntegrand Q t f x p).le)

private theorem phaseIntegrand_section (Q t : ℝ) (f : ModeDensity) (x : Space3) (l : ℤ) (k : Space3) :
    phaseIntegrand Q t f x (l, k) = cis ((l : ℝ) * (t + Q * x 2) + ⟪k, x⟫_ℝ) * f l k := by
  unfold phaseIntegrand phaseFrequency shiftedFrequency
  rw [inner_add_left, real_inner_smul_left]
  have ha : ⟪axis (2 : Axis), x⟫_ℝ = x 2 := by
    rw [real_inner_comm]
    simp [axis, EuclideanSpace.inner_single_right]
  rw [ha]
  congr 2
  ring

theorem evalMode_eq_phaseFrequencyIntegral {f : ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ l, Measurable (f l))
    (h : Integrable (fun p : PhaseFrequency => f p.1 p.2) phaseFrequencyMeasure) :
    evalMode Q f t x =
      (auxFourierNormalization : ℂ) * ∫ p, phaseIntegrand Q t f x p ∂phaseFrequencyMeasure := by
  have hi := phaseIntegrand_integrable Q t x hf h
  rw [evalMode, phaseFrequencyMeasure, integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  congr 1
  apply tsum_congr
  intro l
  exact integral_congr_ae (Eventually.of_forall fun k => (phaseIntegrand_section Q t f x l k).symm)

theorem continuous_evalMode_of_integrable {f : ModeDensity} (Q t : ℝ)
    (hf : ∀ l, Measurable (f l))
    (hi : Integrable (fun p : PhaseFrequency => f p.1 p.2) phaseFrequencyMeasure) :
    Continuous (evalMode Q f t) := by
  have h : evalMode Q f t = fun y =>
      (auxFourierNormalization : ℂ) * ∫ p, phaseIntegrand Q t f y p ∂phaseFrequencyMeasure :=
    funext fun y => evalMode_eq_phaseFrequencyIntegral Q t y hf hi
  rw [h]
  apply continuous_const.mul
  refine continuous_of_dominated
    (fun x => (phaseIntegrand_measurable Q t f hf x).aestronglyMeasurable)
    (fun x => .of_forall fun p => (norm_phaseIntegrand Q t f x p).le)
    hi.norm (.of_forall fun p => ?_)
  unfold phaseIntegrand cis
  fun_prop

private def phaseIntegrandDerivative (Q t : ℝ) (f : ModeDensity) (x : Space3)
    (p : PhaseFrequency) : Space3 →L[ℝ] ℂ :=
  (innerSL ℝ (phaseFrequency Q p)).smulRight (Complex.I * phaseIntegrand Q t f x p)

private theorem phaseIntegrand_hasFDerivAt (Q t : ℝ) (f : ModeDensity) (x : Space3) (p : PhaseFrequency) :
    HasFDerivAt (fun y => phaseIntegrand Q t f y p) (phaseIntegrandDerivative Q t f x p) x := by
  let A := innerSL ℝ (phaseFrequency Q p)
  let a := (p.1 : ℝ) * t
  have h : HasFDerivAt (fun y => a + A y) A x := A.hasFDerivAt.const_add a
  have h₁ : HasFDerivAt (fun y => Complex.I * ((a + A y : ℝ) : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp A)) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x h).const_mul Complex.I
  have he := h₁.cexp.mul_const (f p.1 p.2)
  have hderiv : f p.1 p.2 • Complex.exp (Complex.I * ((a + A x : ℝ) : ℂ)) •
      (Complex.I • Complex.ofRealCLM.comp A) = phaseIntegrandDerivative Q t f x p := by
    ext v
    simp only [phaseIntegrandDerivative, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      phaseIntegrand, cis, Complex.real_smul, a, A, innerSL_apply_apply]
    ring
  rw [hderiv] at he
  exact he

private theorem norm_phaseIntegrandDerivative (Q t : ℝ) (f : ModeDensity) (x : Space3)
    (p : PhaseFrequency) :
    ‖phaseIntegrandDerivative Q t f x p‖ = ‖phaseFrequency Q p‖ * ‖f p.1 p.2‖ := by
  calc
    _ = ‖innerSL ℝ (phaseFrequency Q p)‖ * ‖Complex.I * phaseIntegrand Q t f x p‖ :=
      ContinuousLinearMap.norm_smulRight_apply _ _
    _ = _ := by
      rw [innerSL_apply_norm, norm_mul, Complex.norm_I, one_mul, norm_phaseIntegrand]

set_option maxHeartbeats 2800000 in
private theorem phaseIntegrandDerivative_integrable {f : ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ l, Measurable (f l))
    (hm : Integrable (fun p : PhaseFrequency => ‖phaseFrequency Q p‖ * ‖f p.1 p.2‖)
      phaseFrequencyMeasure) :
    Integrable (phaseIntegrandDerivative Q t f x) phaseFrequencyMeasure := by
  have hLeft : Measurable (fun p => innerSL ℝ (phaseFrequency Q p)) :=
    (innerSL ℝ).continuous.measurable.comp (phaseFrequency_measurable Q)
  have hRight : Measurable (fun p => Complex.I * phaseIntegrand Q t f x p) :=
    measurable_const.mul (phaseIntegrand_measurable Q t f hf x)
  have hcont : Continuous (fun u : (Space3 →L[ℝ] ℝ) × ℂ =>
      (ContinuousLinearMap.smulRightL ℝ Space3 ℂ u.1) u.2) :=
    ((ContinuousLinearMap.smulRightL ℝ Space3 ℂ).continuous.comp continuous_fst).clm_apply continuous_snd
  have hmeas : Measurable (phaseIntegrandDerivative Q t f x) :=
    hcont.measurable.comp (hLeft.prodMk hRight)
  exact hm.mono' hmeas.aestronglyMeasurable
    (.of_forall fun p => (norm_phaseIntegrandDerivative Q t f x p).le)

private theorem hasFDerivAt_phaseFrequencyIntegral {f : ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ l, Measurable (f l))
    (hi : Integrable (fun p : PhaseFrequency => f p.1 p.2) phaseFrequencyMeasure)
    (hm : Integrable (fun p : PhaseFrequency => ‖phaseFrequency Q p‖ * ‖f p.1 p.2‖)
      phaseFrequencyMeasure) :
    HasFDerivAt (fun y => ∫ p, phaseIntegrand Q t f y p ∂phaseFrequencyMeasure)
      (∫ p, phaseIntegrandDerivative Q t f x p ∂phaseFrequencyMeasure) x := by
  have hdi := phaseIntegrandDerivative_integrable Q t x hf hm
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y => phaseIntegrand Q t f y) (F' := fun y => phaseIntegrandDerivative Q t f y)
    (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    (Eventually.of_forall fun y => (phaseIntegrand_measurable Q t f hf y).aestronglyMeasurable)
    (phaseIntegrand_integrable Q t x hf hi) hdi.aestronglyMeasurable
    (Eventually.of_forall fun p y _ => (norm_phaseIntegrandDerivative Q t f y p).le)
    hm (Eventually.of_forall fun p y _ => phaseIntegrand_hasFDerivAt Q t f y p)

theorem phaseFrequencyIntegrable_modeDerivative {f : ModeDensity} (Q : ℝ) (i : Axis)
    (hf : ∀ l, Measurable (f l))
    (hm : Integrable (fun p : PhaseFrequency => ‖phaseFrequency Q p‖ * ‖f p.1 p.2‖)
      phaseFrequencyMeasure) :
    Integrable (fun p : PhaseFrequency => phaseModeDerivative Q i f p.1 p.2) phaseFrequencyMeasure := by
  refine hm.mono' (measurable_from_prod_countable_right (phaseModeDerivative_measurable Q i hf)
    ).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [phaseModeDerivative, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_auxModeMultiplier_le Q i p.1 p.2) (norm_nonneg _)

theorem fderiv_evalMode_apply_axis {f : ModeDensity} (Q t : ℝ) (x : Space3) (i : Axis)
    (hf : ∀ l, Measurable (f l))
    (hi : Integrable (fun p : PhaseFrequency => f p.1 p.2) phaseFrequencyMeasure)
    (hm : Integrable (fun p : PhaseFrequency => ‖phaseFrequency Q p‖ * ‖f p.1 p.2‖)
      phaseFrequencyMeasure) :
    fderiv ℝ (evalMode Q f t) x (axis i) = evalMode Q (phaseModeDerivative Q i f) t x := by
  have hdi := phaseIntegrandDerivative_integrable Q t x hf hm
  have hD := hasFDerivAt_phaseFrequencyIntegral Q t x hf hi hm
  have hmD : ∀ l, Measurable (phaseModeDerivative Q i f l) := phaseModeDerivative_measurable Q i hf
  have hiD := phaseFrequencyIntegrable_modeDerivative Q i hf hm
  have he : evalMode Q f t = fun y =>
      (auxFourierNormalization : ℂ) * ∫ p, phaseIntegrand Q t f y p ∂phaseFrequencyMeasure :=
    funext fun y => evalMode_eq_phaseFrequencyIntegral Q t y hf hi
  rw [he]
  rw [(hD.const_mul (auxFourierNormalization : ℂ)).fderiv,
    evalMode_eq_phaseFrequencyIntegral Q t x hmD hiD]
  change (auxFourierNormalization : ℂ) * (∫ p, phaseIntegrandDerivative Q t f x p ∂phaseFrequencyMeasure) (axis i) =
    (auxFourierNormalization : ℂ) * ∫ p, phaseIntegrand Q t (phaseModeDerivative Q i f) x p ∂phaseFrequencyMeasure
  congr 1
  let ev := ContinuousLinearMap.apply ℝ ℂ (axis i)
  change ev _ = _
  rw [← ev.integral_comp_comm hdi]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change (innerSL ℝ (phaseFrequency Q p)).smulRight (Complex.I * phaseIntegrand Q t f x p) (axis i) = _
  have hk : ⟪shiftedFrequency Q p.1 p.2, axis i⟫_ℝ = shiftedFrequency Q p.1 p.2 i := by
    simp [axis, EuclideanSpace.inner_single_right]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Complex.real_smul,
    phaseIntegrand, phaseModeDerivative, auxModeMultiplier_eq_shifted, phaseFrequency, hk]
  ring

theorem contDiff_one_evalMode {f : ModeDensity} (Q t : ℝ)
    (hf : ∀ l, Measurable (f l))
    (hi : Integrable (fun p : PhaseFrequency => f p.1 p.2) phaseFrequencyMeasure)
    (hm : Integrable (fun p : PhaseFrequency => ‖phaseFrequency Q p‖ * ‖f p.1 p.2‖)
      phaseFrequencyMeasure) : ContDiff ℝ 1 (evalMode Q f t) := by
  have hD (x : Space3) := (hasFDerivAt_phaseFrequencyIntegral Q t x hf hi hm).const_mul
    (auxFourierNormalization : ℂ)
  have he : evalMode Q f t = fun y =>
      (auxFourierNormalization : ℂ) * ∫ p, phaseIntegrand Q t f y p ∂phaseFrequencyMeasure :=
    funext fun y => evalMode_eq_phaseFrequencyIntegral Q t y hf hi
  have hcont : Continuous (fun y => ∫ p, phaseIntegrandDerivative Q t f y p ∂phaseFrequencyMeasure) := by
    refine continuous_of_dominated
      (fun y => (phaseIntegrandDerivative_integrable Q t y hf hm).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun p => ?_) hm (Eventually.of_forall fun p => ?_)
    · exact (norm_phaseIntegrandDerivative Q t f y p).le
    · refine ((ContinuousLinearMap.smulRightL ℝ Space3 ℂ (innerSL ℝ (phaseFrequency Q p))).continuous.comp
        (continuous_const.mul ?_))
      unfold phaseIntegrand cis
      fun_prop
  rw [he, contDiff_one_iff_fderiv]
  refine ⟨fun x => (hD x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (fun y => (auxFourierNormalization : ℂ) *
      ∫ p, phaseIntegrand Q t f y p ∂phaseFrequencyMeasure) =
      fun y => (auxFourierNormalization : ℂ) •
        (∫ p, phaseIntegrandDerivative Q t f y p ∂phaseFrequencyMeasure) :=
    funext fun y => (hD y).fderiv
  rw [hfderiv]
  exact hcont.const_smul (auxFourierNormalization : ℂ)

theorem evalMode_congr_ae {f g : ModeDensity} (Q t : ℝ) (x : Space3)
    (h : ∀ l, f l =ᵐ[volume] g l) : evalMode Q f t x = evalMode Q g t x := by
  unfold evalMode
  congr 1
  apply tsum_congr
  intro l
  exact integral_congr_ae ((h l).mono fun k hk => by
    dsimp only
    rw [hk])

theorem evalMode_finsetSum_integrable {ι : Type*} (A : Finset ι) (f : ι → ModeDensity)
    (Q t : ℝ) (x : Space3) (hf : ∀ i ∈ A, ∀ l, Measurable (f i l))
    (hi : ∀ i ∈ A, Integrable (fun p : PhaseFrequency => f i p.1 p.2) phaseFrequencyMeasure) :
    evalMode Q (∑ i ∈ A, f i) t x = ∑ i ∈ A, evalMode Q (f i) t x := by
  have hmeas (l : ℤ) : Measurable ((∑ i ∈ A, f i) l) := by
    have he : (∑ i ∈ A, f i) l = fun k => ∑ i ∈ A, f i l k := by
      funext k
      simp only [Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum A (fun i hi' => hf i hi' l)
  have hInt : Integrable (fun p : PhaseFrequency => (∑ i ∈ A, f i) p.1 p.2) phaseFrequencyMeasure := by
    simpa only [Finset.sum_apply] using integrable_finsetSum A hi
  have hsum : phaseIntegrand Q t (∑ i ∈ A, f i) x = fun p => ∑ i ∈ A, phaseIntegrand Q t (f i) x p := by
    funext p
    simp only [phaseIntegrand, Finset.sum_apply, Finset.mul_sum]
  rw [evalMode_eq_phaseFrequencyIntegral Q t x hmeas hInt, hsum,
    integral_finsetSum A (fun i hi' => phaseIntegrand_integrable Q t x (hf i hi') (hi i hi')),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi' => (evalMode_eq_phaseFrequencyIntegral Q t x (hf i hi') (hi i hi')).symm

end QG.Scalar.Geometry.AuxiliaryPrice
