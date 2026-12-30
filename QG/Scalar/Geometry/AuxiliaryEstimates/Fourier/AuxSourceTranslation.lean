import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceSpace
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationGraph
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Frequency moments control the derivatives of translated sources. -/

noncomputable section
open Filter MeasureTheory Asymptotics
open scoped ENNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The ℓ¹ size of the frequencies dual to the translation parameter. -/
def translationFrequencySize (freq : ι → ℤ → Space3 → ℝ) (l : ℤ) (k : Space3) : ℝ :=
  ∑ i, |freq i l k|

private theorem translationFrequencySize_nonneg (freq : ι → ℤ → Space3 → ℝ) (l : ℤ) (k : Space3) :
    0 ≤ translationFrequencySize freq l k := Finset.sum_nonneg fun _ _ => abs_nonneg _

def translationArgument (freq : ι → ℤ → Space3 → ℝ) (x : ι → ℝ) (l : ℤ) (k : Space3) : ℝ :=
  ∑ i, freq i l k * x i

private theorem translationArgument_add (freq : ι → ℤ → Space3 → ℝ) (x y : ι → ℝ) (l : ℤ) (k : Space3) :
    translationArgument freq (x + y) l k = translationArgument freq x l k + translationArgument freq y l k := by
  simp only [translationArgument, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem translationArgument_abs_le (freq : ι → ℤ → Space3 → ℝ) (x : ι → ℝ) (l : ℤ) (k : Space3) :
    |translationArgument freq x l k| ≤ translationFrequencySize freq l k * ‖x‖ := by
  unfold translationArgument translationFrequencySize
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i) (abs_nonneg _)

/-- Translate prescribed Fourier densities using the chosen frequency coordinates. -/
def sourceTranslationModes (freq : ι → ℤ → Space3 → ℝ) (x : ι → ℝ) (f : ModeDensity) : ModeDensity :=
  fun l k => cis (translationArgument freq x l k) * f l k

private theorem sourceTranslationModes_measurable (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) (x : ι → ℝ) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (l : ℤ) :
    Measurable (sourceTranslationModes freq x f l) := by
  unfold sourceTranslationModes translationArgument cis
  fun_prop

omit [Fact (1 ≤ p)] in
private theorem sourceTranslationModes_norm (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) (x : ι → ℝ) (s : ℕ) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm s p (sourceTranslationModes freq x f) = modeSourceNorm s p f := by
  unfold modeSourceNorm
  apply tsum_congr
  intro l
  apply eLpNorm_congr_norm_ae
    (weightedMode_measurable (sourceTranslationModes_measurable freq hfreq x hf l).aestronglyMeasurable)
    (weightedMode_measurable (hf l).aestronglyMeasurable)
  exact .of_forall fun k => by
    simp only [weightedMode, sourceTranslationModes, cis, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Translation of a weighted Fourier source as an element of its complete space. -/
def sourceTranslation (freq : ι → ℤ → Space3 → ℝ) (hfreq : ∀ i l, Measurable (freq i l)) {s : ℕ}
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (h₀ : modeSourceNorm s p f < (∞ : ℝ≥0∞)) (x : ι → ℝ) :
    HarmonicLp p :=
  sourceOfMode ((sourceTranslationModes_norm freq hfreq x s hf).trans_lt h₀)

theorem sourceDensity_sourceTranslation (freq : ι → ℤ → Space3 → ℝ) (hfreq : ∀ i l, Measurable (freq i l)) {s : ℕ}
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (h₀ : modeSourceNorm s p f < (∞ : ℝ≥0∞)) (x : ι → ℝ) (l : ℤ) :
    sourceDensity s (sourceTranslation freq hfreq hf h₀ x) l =ᵐ[volume] sourceTranslationModes freq x f l :=
  sourceDensity_sourceOfMode _ l

omit [Fact (1 ≤ p)] in
private theorem modeSourceNorm_le_of_norm_le {s : ℕ} {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h : ∀ l k, ‖f l k‖ ≤ ‖g l k‖) :
    modeSourceNorm s p f ≤ modeSourceNorm s p g := by
  unfold modeSourceNorm
  apply ENNReal.tsum_le_tsum
  intro l
  apply eLpNorm_mono (weightedMode_measurable (hf l).aestronglyMeasurable)
  intro k
  simp only [weightedMode, norm_mul]
  exact mul_le_mul_of_nonneg_left (h l k) (norm_nonneg _)

private def generatorMode (freq : ι → ℤ → Space3 → ℝ) (f : ModeDensity) (i : ι) : ModeDensity :=
  fun l k => (Complex.I * (freq i l k : ℂ)) * f l k

omit [Fintype ι] in
private theorem generatorMode_measurable (freq : ι → ℤ → Space3 → ℝ) (hfreq : ∀ i l, Measurable (freq i l))
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (i : ι) (l : ℤ) : Measurable (generatorMode freq f i l) := by
  unfold generatorMode
  fun_prop

/-- Finite polynomial frequency moment in the same weighted source norm. -/
def sourceMoment (s : ℕ) (p : ℝ≥0∞) (freq : ι → ℤ → Space3 → ℝ) (f : ModeDensity) (n : ℕ) : ℝ≥0∞ :=
  modeSourceNorm s p (fun l k => ((translationFrequencySize freq l k : ℂ) ^ n) * f l k)

omit [Fact (1 ≤ p)] in
private theorem sourceMoment_zero (s : ℕ) (freq : ι → ℤ → Space3 → ℝ) (f : ModeDensity) :
    sourceMoment s p freq f 0 = modeSourceNorm s p f := by simp only [sourceMoment, pow_zero, one_mul]

omit [Fact (1 ≤ p)] in
private theorem sourceMoment_generatorMode_le {s : ℕ} (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (i : ι) (n : ℕ) :
    sourceMoment s p freq (generatorMode freq f i) n ≤ sourceMoment s p freq f (n + 1) := by
  unfold sourceMoment
  apply modeSourceNorm_le_of_norm_le
  · intro l
    have hm : Measurable (translationFrequencySize freq l) := Finset.measurable_sum _ fun j _ => (hfreq j l).abs
    exact ((Complex.continuous_ofReal.measurable.comp hm).pow_const n).mul (generatorMode_measurable freq hfreq hf i l)
  · intro l k
    have hle : |freq i l k| ≤ translationFrequencySize freq l k :=
      Finset.single_le_sum (fun j _ => abs_nonneg (freq j l k)) (Finset.mem_univ i)
    simp only [generatorMode, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (translationFrequencySize_nonneg freq l k), pow_succ, ← mul_assoc]
    simp only [mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (pow_nonneg (translationFrequencySize_nonneg freq l k) _)) (norm_nonneg _)

private theorem norm_cis_linear_remainder (u : ℝ) : ‖cis u - 1 - Complex.I * (u : ℂ)‖ ≤ 2 * |u| ^ 2 := by
  by_cases h : |u| ≤ 1
  · have h' : ‖Complex.I * (u : ℂ)‖ ≤ 1 := by simpa only [norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] using h
    refine (Complex.norm_exp_sub_one_sub_id_le h').trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith only [sq_nonneg |u|]
  · have h' : 1 ≤ |u| := (lt_of_not_ge h).le
    calc
      _ ≤ ‖cis u - 1‖ + ‖Complex.I * (u : ℂ)‖ := norm_sub_le _ _
      _ ≤ |u| + |u| := by
        have he : ‖cis u - 1‖ ≤ |u| := by simpa only [cis, Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u))
        simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using
          add_le_add he (le_refl |u|)
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr h') (abs_nonneg u)]

private theorem sourceDensity_real_smul (s : ℕ) (a : ℝ) (f : HarmonicLp p) (l : ℤ) :
    sourceDensity s (a • f) l =ᵐ[volume] (fun k => (a : ℂ) * sourceDensity s f l k) := by
  have h := sourceDensity_smul s (a : ℂ) f l
  rw [show (a : ℂ) • f = a • f from algebraMap_smul ℂ a f] at h
  exact h

private theorem sourceDensity_sum (s : ℕ) {σ : Type*} (S : Finset σ) (f : σ → HarmonicLp p) (l : ℤ) :
    sourceDensity s (∑ i ∈ S, f i) l =ᵐ[volume] fun k => ∑ i ∈ S, sourceDensity s (f i) l k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure Space3)] with k hk
    simp only [sourceDensity, lp.coeFn_zero, Pi.zero_apply, hk, mul_zero]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [sourceDensity_add s (f i) (∑ j ∈ S, f j) l, ih] with k hk hS
    simp only [hk, Pi.add_apply, hS]

omit [Fact (1 ≤ p)] in
private theorem generatorMode_finite {s : ℕ} (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₁ : sourceMoment s p freq f 1 < (∞ : ℝ≥0∞)) (i : ι) : modeSourceNorm s p (generatorMode freq f i) < (∞ : ℝ≥0∞) := by
  rw [← sourceMoment_zero s freq]
  exact (sourceMoment_generatorMode_le freq hfreq hf i 0).trans_lt h₁

private def sourceTranslationDerivative (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) {s : ℕ} {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₁ : sourceMoment s p freq f 1 < (∞ : ℝ≥0∞)) (x : ι → ℝ) : (ι → ℝ) →L[ℝ] HarmonicLp p :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight
    (sourceTranslation freq hfreq (generatorMode_measurable freq hfreq hf i)
      (generatorMode_finite freq hfreq hf h₁ i) x)

private theorem sourceDensity_translationDerivative (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) {s : ℕ} {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₁ : sourceMoment s p freq f 1 < (∞ : ℝ≥0∞)) (x y : ι → ℝ) (l : ℤ) :
    sourceDensity s (sourceTranslationDerivative freq hfreq hf h₁ x y) l =ᵐ[volume]
      fun k => (Complex.I * (translationArgument freq y l k : ℂ)) * sourceTranslationModes freq x f l k := by
  let T (i : ι) := sourceTranslation freq hfreq (generatorMode_measurable freq hfreq hf i)
    (generatorMode_finite freq hfreq hf h₁ i) x
  have hT (i : ι) : sourceDensity s (y i • T i) l =ᵐ[volume]
      fun k => (y i : ℂ) * sourceTranslationModes freq x (generatorMode freq f i) l k := by
    filter_upwards [sourceDensity_real_smul s (y i) (T i) l,
      sourceDensity_sourceTranslation freq hfreq (generatorMode_measurable freq hfreq hf i)
        (generatorMode_finite freq hfreq hf h₁ i) x l] with k h₀ h₁k
    rw [h₀, h₁k]
  have h' : sourceTranslationDerivative freq hfreq hf h₁ x y = ∑ i, y i • T i := by
    simp only [sourceTranslationDerivative, T, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rw [h']
  filter_upwards [sourceDensity_sum s Finset.univ (fun i => y i • T i) l, ae_all_iff.mpr hT] with k hs hk
  rw [hs]
  simp only [hk, sourceTranslationModes, generatorMode, translationArgument, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def translationRemainder (freq : ι → ℤ → Space3 → ℝ)
    (x y : ι → ℝ) (f : ModeDensity) : ModeDensity :=
  fun l k => sourceTranslationModes freq (x + y) f l k - sourceTranslationModes freq x f l k -
    (Complex.I * (translationArgument freq y l k : ℂ)) * sourceTranslationModes freq x f l k

omit [Fact (1 ≤ p)] in
private theorem translationRemainder_norm_le (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) {s : ℕ} {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (x y : ι → ℝ) :
    modeSourceNorm s p (translationRemainder freq x y f) ≤ ‖((2 * ‖y‖ ^ 2 : ℝ) : ℂ)‖ₑ *
      sourceMoment s p freq f 2 := by
  rw [sourceMoment, ← modeSourceNorm_const_mul]
  apply modeSourceNorm_le_of_norm_le
  · intro l
    have h (z : ι → ℝ) := sourceTranslationModes_measurable freq hfreq z hf l
    have ha : Measurable (translationArgument freq y l) :=
      Finset.measurable_sum _ fun i _ => (hfreq i l).mul_const _
    exact ((h (x + y)).sub (h x)).sub ((measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ha)).mul (h x))
  · intro l k
    have he (u v : ℝ) : cis (u + v) = cis u * cis v := by
      simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
    simp only [translationRemainder, sourceTranslationModes, translationArgument_add, he]
    have hr : cis (translationArgument freq x l k) * cis (translationArgument freq y l k) * f l k -
        cis (translationArgument freq x l k) * f l k -
        Complex.I * (translationArgument freq y l k : ℂ) * (cis (translationArgument freq x l k) * f l k) =
        (cis (translationArgument freq y l k) - 1 - Complex.I * (translationArgument freq y l k : ℂ)) *
          (cis (translationArgument freq x l k) * f l k) := by ring
    rw [hr]
    simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (translationFrequencySize_nonneg freq l k),
      abs_of_nonneg (norm_nonneg y), abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), ← mul_assoc]
    simp only [mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ 2 * |translationArgument freq y l k| ^ 2 := norm_cis_linear_remainder _
      _ ≤ 2 * (translationFrequencySize freq l k * ‖y‖) ^ 2 := by
        gcongr
        exact translationArgument_abs_le freq y l k
      _ = _ := by ring

private theorem sourceTranslation_hasFDerivAt (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) {s : ℕ} {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₀ : modeSourceNorm s p f < (∞ : ℝ≥0∞)) (h₁ : sourceMoment s p freq f 1 < (∞ : ℝ≥0∞))
    (h₂ : sourceMoment s p freq f 2 < (∞ : ℝ≥0∞)) (x : ι → ℝ) :
    HasFDerivAt (sourceTranslation freq hfreq hf h₀) (sourceTranslationDerivative freq hfreq hf h₁ x) x := by
  let Z := sourceTranslation freq hfreq hf h₀
  let D := sourceTranslationDerivative freq hfreq hf h₁ x
  have h (y : ι → ℝ) : ‖Z (x + y) - Z x - D y‖ ≤ (2 * (sourceMoment s p freq f 2).toReal) * ‖y‖ ^ 2 := by
    have hρ (l : ℤ) : sourceDensity s (Z (x + y) - Z x - D y) l =ᵐ[volume]
        translationRemainder freq x y f l := by
      filter_upwards [sourceDensity_sub s (Z (x + y) - Z x) (D y) l,
        sourceDensity_sub s (Z (x + y)) (Z x) l,
        sourceDensity_sourceTranslation freq hfreq hf h₀ (x + y) l,
        sourceDensity_sourceTranslation freq hfreq hf h₀ x l,
        sourceDensity_translationDerivative freq hfreq hf h₁ x y l] with k hsub hsub' hy hx hd
      simp only [hsub, Pi.sub_apply, hsub', Z, D, hy, hx, hd, translationRemainder]
    have hb := translationRemainder_norm_le (p := p) freq hfreq (s := s) hf x y
    rw [← modeSourceNorm_congr_ae hρ, modeSourceNorm_sourceDensity] at hb
    have ht := ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top h₂).ne hb
    simpa only [ENNReal.toReal_mul, toReal_enorm, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ 2 * ‖y‖ ^ 2 by positivity), mul_right_comm] using ht
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  have hO : (fun y => Z (x + y) - Z x - D y) =O[𝓝 0] (fun y => ‖y‖ ^ 2) :=
    IsBigO.of_bound (2 * (sourceMoment s p freq f 2).toReal)
      (.of_forall fun y => by simpa only [Real.norm_of_nonneg (sq_nonneg ‖y‖)] using h y)
  exact hO.trans_isLittleO (isLittleO_norm_pow_id (by decide : 1 < 2))

/-- Finite frequency moments at each order imply smooth translation into
that same weighted harmonic space. No exponential moment is required. -/
theorem contDiff_sourceTranslation (freq : ι → ℤ → Space3 → ℝ)
    (hfreq : ∀ i l, Measurable (freq i l)) {s : ℕ} {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₀ : modeSourceNorm s p f < (∞ : ℝ≥0∞)) (hm : ∀ n, sourceMoment s p freq f n < (∞ : ℝ≥0∞)) :
    ContDiff ℝ (∞ : ℕ∞ω) (sourceTranslation freq hfreq hf h₀) := by
  have aux (n : ℕ) : ∀ (f : ModeDensity) (hf : ∀ l, Measurable (f l))
      (h₀ : modeSourceNorm s p f < (∞ : ℝ≥0∞)), (∀ m, sourceMoment s p freq f m < (∞ : ℝ≥0∞)) →
      ContDiff ℝ n (sourceTranslation freq hfreq hf h₀) := by
    induction n with
    | zero =>
      intro f hf h₀ hm
      apply contDiff_zero.mpr
      exact Differentiable.continuous fun x =>
        (sourceTranslation_hasFDerivAt freq hfreq hf h₀ (hm 1) (hm 2) x).differentiableAt
    | succ n ih =>
      intro f hf h₀ hm
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨sourceTranslationDerivative freq hfreq hf (hm 1), ?_,
        fun x => sourceTranslation_hasFDerivAt freq hfreq hf h₀ (hm 1) (hm 2) x⟩
      unfold sourceTranslationDerivative
      apply ContDiff.sum
      intro i _
      let L := ContinuousLinearMap.smulRightL ℝ (ι → ℝ) (HarmonicLp p) (ContinuousLinearMap.proj i)
      exact L.contDiff.comp (ih _ (generatorMode_measurable freq hfreq hf i)
        (generatorMode_finite freq hfreq hf (hm 1) i)
        (fun m => (sourceMoment_generatorMode_le freq hfreq hf i m).trans_lt (hm (m + 1))))
  exact (contDiff_all_iff_nat.mpr fun n => aux n f hf h₀ hm) (⊤ : ℕ∞)

end QG.Scalar.Geometry.AuxiliaryPrice
