import QG.Scalar.Fields.SplitStress.LabSplitTime

/-! Spatial averaging and normalized multipliers for the ordinary split rows. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open Canonical.AppliedStress (centerBump)
open Boson.Labels (transformSchwartz transformSchwartz_apply)

set_option autoImplicit false

private theorem normalization_pos : 0 < labSplitFourierNormalization := by
  unfold labSplitFourierNormalization
  positivity

private theorem normalization_ne_zero : (labSplitFourierNormalization : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr normalization_pos.ne'

/-- The fixed spatial profile with its zero-frequency value divided out. -/
def labSplitNormalizedProfile (R : Smoothing) (q : Space3) : ℂ :=
  transform R.u q / (labSplitFourierNormalization : ℂ)

/-- The normalized profile of the bump of width `(n + 1)⁻¹`. -/
def labSplitStageProfile (R : Smoothing) (n : ℕ) (k : Space3) : ℂ :=
  labSplitNormalizedProfile R (((n + 1 : ℝ)⁻¹) • k)

private theorem normalizedProfile_norm_le (R : Smoothing) (k : Space3) :
    ‖labSplitNormalizedProfile R k‖ ≤ 1 := by
  rw [labSplitNormalizedProfile, norm_div, Complex.norm_real, Real.norm_of_nonneg normalization_pos.le,
    div_le_one normalization_pos]
  exact labSplitFourierProfile_norm_le R k

private theorem normalizedProfile_continuous (R : Smoothing) :
    Continuous (labSplitNormalizedProfile R) := by
  have h : Continuous (fun k : Space3 => transform R.u k) := by
    simp_rw [← transformSchwartz_apply]
    exact (transformSchwartz R.u).continuous
  exact h.div_const _

private theorem stageProfile_continuous (R : Smoothing) (n : ℕ) :
    Continuous (labSplitStageProfile R n) := by
  have h : Continuous (fun k : Space3 => ((n + 1 : ℝ)⁻¹) • k) := by fun_prop
  exact (normalizedProfile_continuous R).comp h

private theorem stageProfile_tendsto (R : Smoothing) (k : Space3) :
    Tendsto (fun n => labSplitStageProfile R n k) atTop (𝓝 1) := by
  have hd := (labSplitFourierProfile_tendsto R k).div_const (labSplitFourierNormalization : ℂ)
  simpa only [labSplitStageProfile, labSplitNormalizedProfile, div_self normalization_ne_zero] using hd

private theorem translationPhase_continuous (r : Space3) :
    Continuous (fun k : Space3 => labSplitTranslationPhase k r) := by
  unfold labSplitTranslationPhase
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))

private theorem translationPhase_add (k l r : Space3) :
    labSplitTranslationPhase (k + l) r =
      labSplitTranslationPhase k r * labSplitTranslationPhase l r := by
  simp only [labSplitTranslationPhase, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem translationPhase_sub (k l r : Space3) :
    labSplitTranslationPhase (k - l) r =
      labSplitTranslationPhase k r * conj (labSplitTranslationPhase l r) := by
  rw [labSplitTranslationPhase, inner_sub_left, Complex.ofReal_sub, mul_sub, sub_eq_add_neg,
    Complex.exp_add, labSplitTranslationPhase, labSplitTranslationPhase, ← Complex.exp_conj]
  simp [map_mul]

private theorem centerPhase_integral (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r q : Space3) :
    (∫ a, (centerBump R ρ r a : ℂ) * labSplitTranslationPhase q a) =
      labSplitTranslationPhase q r * labSplitNormalizedProfile R (ρ • q) := by
  have h := labSplitSpace_transform R hρ r q
  change (labSplitFourierNormalization : ℂ) *
    (∫ a, labSplitTranslationPhase q a * (labSplitSpace R ρ hρ r a : ℂ)) = _ at h
  simp_rw [labSplit_centerFormula] at h
  have h' := congrArg (fun z : ℂ => z / (labSplitFourierNormalization : ℂ)) h
  rw [mul_div_cancel_left₀ _ normalization_ne_zero, mul_div_assoc] at h'
  calc
    _ = ∫ a, labSplitTranslationPhase q a * (centerBump R ρ r a : ℂ) :=
      integral_congr_ae (ae_of_all _ fun a => mul_comm _ _)
    _ = _ := h'

/-- Spatial averaging of a creation and annihilation leg extracts the momentum
difference, with one normalized spatial centre profile. -/
theorem labSplitMixed_centerFactor (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (r k l : Space3) :
    (∫ a, (centerBump R ρ r a : ℂ) * transform (labSplitBump R n a) k *
      conj (transform (labSplitBump R n a) l)) =
      labSplitTranslationPhase (k - l) r * labSplitNormalizedProfile R (ρ • (k - l)) *
        transform R.u (((n + 1 : ℝ)⁻¹) • k) * conj (transform R.u (((n + 1 : ℝ)⁻¹) • l)) := by
  simp_rw [labSplitBump_transform, map_mul]
  calc
    _ = (∫ a, (centerBump R ρ r a : ℂ) * labSplitTranslationPhase (k - l) a) *
        (transform R.u (((n + 1 : ℝ)⁻¹) • k) * conj (transform R.u (((n + 1 : ℝ)⁻¹) • l))) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun a => by simp only [translationPhase_sub]; ring
    _ = _ := by rw [centerPhase_integral R hρ]; ring

/-- Spatial averaging of two creation legs extracts the momentum sum. -/
theorem labSplitPure_centerFactor (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (r k l : Space3) :
    (∫ a, (centerBump R ρ r a : ℂ) * transform (labSplitBump R n a) k *
      transform (labSplitBump R n a) l) =
      labSplitTranslationPhase (k + l) r * labSplitNormalizedProfile R (ρ • (k + l)) *
        transform R.u (((n + 1 : ℝ)⁻¹) • k) * transform R.u (((n + 1 : ℝ)⁻¹) • l) := by
  simp_rw [labSplitBump_transform]
  calc
    _ = (∫ a, (centerBump R ρ r a : ℂ) * labSplitTranslationPhase (k + l) a) *
        (transform R.u (((n + 1 : ℝ)⁻¹) • k) * transform R.u (((n + 1 : ℝ)⁻¹) • l)) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun a => by simp only [translationPhase_add]; ring
    _ = _ := by rw [centerPhase_integral R hρ]; ring

/-- The mixed multiplier after the spatial envelope at the momentum
difference has been factored into the kernel. -/
def labSplitMixedMultiplier (R : Smoothing) (ρ : ℝ) (r : Space3) (n : ℕ) (k l : Space3) : ℂ :=
  labSplitTranslationPhase (k - l) r * labSplitStageProfile R n k *
    conj (labSplitStageProfile R n l) * labSplitTimeFactor R ρ (‖k‖ - ‖l‖)

def labSplitMixedMultiplierLimit (R : Smoothing) (ρ : ℝ) (r k l : Space3) : ℂ :=
  labSplitTranslationPhase (k - l) r * labSplitTimeFactor R ρ (‖k‖ - ‖l‖)

/-- The same-sign spatial multiplier before the time factor. -/
def labSplitPureMultiplier (R : Smoothing) (ρ : ℝ) (r : Space3) (n : ℕ) (k l : Space3) : ℂ :=
  labSplitTranslationPhase (k + l) r * labSplitNormalizedProfile R (ρ • (k + l)) *
    labSplitStageProfile R n k * labSplitStageProfile R n l

def labSplitPureMultiplierLimit (R : Smoothing) (ρ : ℝ) (r k l : Space3) : ℂ :=
  labSplitTranslationPhase (k + l) r * labSplitNormalizedProfile R (ρ • (k + l))

private theorem mul_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul ha hb (norm_nonneg b) (by positivity : (0 : ℝ) ≤ 1)

theorem labSplitMixedMultiplier_norm_le (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ)
    (r : Space3) (n : ℕ) (k l : Space3) : ‖labSplitMixedMultiplier R ρ r n k l‖ ≤ 1 :=
  mul_norm_le_one (mul_norm_le_one
    (mul_norm_le_one (labSplitTranslationPhase_norm _ _).le (normalizedProfile_norm_le R _))
    ((Complex.norm_conj _).trans_le (normalizedProfile_norm_le R _)))
    (labSplitTimeFactor_norm_le_one R hρ _)

theorem labSplitPureMultiplier_norm_le (R : Smoothing) (ρ : ℝ) (r : Space3)
    (n : ℕ) (k l : Space3) : ‖labSplitPureMultiplier R ρ r n k l‖ ≤ 1 :=
  mul_norm_le_one (mul_norm_le_one
    (mul_norm_le_one (labSplitTranslationPhase_norm _ _).le (normalizedProfile_norm_le R _))
    (normalizedProfile_norm_le R _)) (normalizedProfile_norm_le R _)

theorem labSplitMixedMultiplier_measurable (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ)
    (r : Space3) (n : ℕ) :
    Measurable (fun p : Space3 × Space3 => labSplitMixedMultiplier R ρ r n p.1 p.2) := by
  unfold labSplitMixedMultiplier
  have hPhase : Continuous (fun p : Space3 × Space3 => labSplitTranslationPhase (p.1 - p.2) r) :=
    (translationPhase_continuous r).comp (continuous_fst.sub continuous_snd)
  have hTime : Continuous (fun p : Space3 × Space3 => labSplitTimeFactor R ρ (‖p.1‖ - ‖p.2‖)) :=
    (labSplitTimeFactor_continuous R hρ).comp (continuous_fst.norm.sub continuous_snd.norm)
  exact (((hPhase.mul ((stageProfile_continuous R n).comp continuous_fst)).mul
    (Complex.continuous_conj.comp ((stageProfile_continuous R n).comp continuous_snd))).mul
    hTime).measurable

theorem labSplitPureMultiplier_measurable (R : Smoothing) (ρ : ℝ) (r : Space3) (n : ℕ) :
    Measurable (fun p : Space3 × Space3 => labSplitPureMultiplier R ρ r n p.1 p.2) := by
  unfold labSplitPureMultiplier
  have hPhase : Continuous (fun p : Space3 × Space3 => labSplitTranslationPhase (p.1 + p.2) r) :=
    (translationPhase_continuous r).comp (continuous_fst.add continuous_snd)
  have hScale : Continuous (fun p : Space3 × Space3 => ρ • (p.1 + p.2)) := by fun_prop
  have hProfile := (normalizedProfile_continuous R).comp hScale
  exact (((hPhase.mul hProfile).mul ((stageProfile_continuous R n).comp continuous_fst)).mul
    ((stageProfile_continuous R n).comp continuous_snd)).measurable

theorem labSplitMixedMultiplier_tendsto (R : Smoothing) (ρ : ℝ) (r k l : Space3) :
    Tendsto (fun n => labSplitMixedMultiplier R ρ r n k l) atTop
      (𝓝 (labSplitMixedMultiplierLimit R ρ r k l)) := by
  have hl := (Complex.continuous_conj.tendsto (1 : ℂ)).comp (stageProfile_tendsto R l)
  simpa only [labSplitMixedMultiplier, labSplitMixedMultiplierLimit, Function.comp_def,
    map_one, mul_one] using
    (((stageProfile_tendsto R k).const_mul (labSplitTranslationPhase (k - l) r)).mul hl).mul_const
      (labSplitTimeFactor R ρ (‖k‖ - ‖l‖))

theorem labSplitPureMultiplier_tendsto (R : Smoothing) (ρ : ℝ) (r k l : Space3) :
    Tendsto (fun n => labSplitPureMultiplier R ρ r n k l) atTop
      (𝓝 (labSplitPureMultiplierLimit R ρ r k l)) := by
  simpa only [labSplitPureMultiplier, labSplitPureMultiplierLimit, mul_one] using
    ((stageProfile_tendsto R k).const_mul
      (labSplitTranslationPhase (k + l) r * labSplitNormalizedProfile R (ρ • (k + l)))).mul
      (stageProfile_tendsto R l)

/-- The annihilation multiplier is the pointwise conjugate of the creation multiplier. -/
theorem labSplitAnnihilationMultiplier (R : Smoothing) (ρ : ℝ) (r : Space3) (n : ℕ) :
    Measurable (fun p : Space3 × Space3 => conj (labSplitPureMultiplier R ρ r n p.1 p.2)) ∧
      ∀ k l, ‖conj (labSplitPureMultiplier R ρ r n k l)‖ ≤ 1 :=
  ⟨Complex.continuous_conj.measurable.comp (labSplitPureMultiplier_measurable R ρ r n),
    fun k l => (Complex.norm_conj _).trans_le (labSplitPureMultiplier_norm_le R ρ r n k l)⟩

theorem labSplitAnnihilationMultiplier_tendsto (R : Smoothing) (ρ : ℝ) (r k l : Space3) :
    Tendsto (fun n => conj (labSplitPureMultiplier R ρ r n k l)) atTop
      (𝓝 (conj (labSplitPureMultiplierLimit R ρ r k l))) :=
  (Complex.continuous_conj.tendsto _).comp (labSplitPureMultiplier_tendsto R ρ r k l)

end QG.Scalar.Fields
