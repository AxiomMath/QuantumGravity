import QG.Scalar.Fields.SplitStress.LabSplitFourier
import QG.Scalar.Fields.SplitStress.LabSplitPure

/-! The physical time window and the same-sign tensor bound for the resolved stress
(`sp:III:stress`). -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open Canonical.AppliedStress (timeBump)

set_option autoImplicit false

private theorem fixedTimeCompact (R : Smoothing) : HasCompactSupport R.f :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport R.f)
    (R.time.2.1.trans Ioo_subset_Icc_self)

/-- The fixed real time profile viewed as a complex Schwartz test. -/
def labSplitTimeTest (R : Smoothing) : SchwartzMap ℝ ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    ((fixedTimeCompact R).toSchwartzMap (contDiff_infty.2 R.time.1))

theorem labSplitTimeTest_apply (R : Smoothing) (s : ℝ) :
    labSplitTimeTest R s = (R.f s : ℂ) := rfl

/-- The prescribed normalized time bump evaluated at physical angular frequency. -/
def labSplitTimeFactor (R : Smoothing) (ρ frequency : ℝ) : ℂ :=
  ∫ s : ℝ, (timeBump R ρ s : ℂ) * Complex.exp (Complex.I * (↑(frequency * s) : ℂ))

/-- With Mathlib's negative Fourier exponent and frequency in cycles, the
physical angular frequency uses the argument `-(ρ * frequency) / (2 * π)`. -/
theorem labSplitTimeFactor_fourier (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (frequency : ℝ) :
    labSplitTimeFactor R ρ frequency = (𝓕 (labSplitTimeTest R)) (-(ρ * frequency) / (2 * Real.pi)) := by
  let F (s : ℝ) := (R.f s : ℂ) * Complex.exp (Complex.I * (↑(ρ * frequency * s) : ℂ))
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hterm (s : ℝ) :
      (timeBump R ρ s : ℂ) * Complex.exp (Complex.I * (↑(frequency * s) : ℂ)) =
        F (s / ρ) / (ρ : ℂ) := by
    have harg : ρ * frequency * (s / ρ) = frequency * s := by field_simp
    dsimp only [F, timeBump]
    rw [harg, Complex.ofReal_div, div_mul_eq_mul_div]
  unfold labSplitTimeFactor
  simp_rw [hterm]
  rw [integral_div, Measure.integral_comp_div, abs_of_pos hρ, Complex.real_smul,
    mul_div_cancel_left₀ _ hρC, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have harg : -2 * Real.pi * s * (-(ρ * frequency) / (2 * Real.pi)) = ρ * frequency * s := by
    field_simp [hπ.ne']
  simp only [F, labSplitTimeTest_apply, smul_eq_mul, harg]
  ac_rfl

/-- The time factor is continuous jointly in positive width and angular frequency. -/
theorem labSplitTimeFactor_continuousOn (R : Smoothing) :
    ContinuousOn (fun p : ℝ × ℝ => labSplitTimeFactor R p.1 p.2) {p | 0 < p.1} := by
  have hm : Continuous (fun p : ℝ × ℝ => -(p.1 * p.2) / (2 * Real.pi)) := by fun_prop
  exact ((𝓕 (labSplitTimeTest R)).continuous.comp hm).continuousOn.congr
    (fun p hp => labSplitTimeFactor_fourier R hp p.2)

theorem labSplitTimeFactor_continuous (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (labSplitTimeFactor R ρ) := by
  rw [show labSplitTimeFactor R ρ = fun frequency =>
    (𝓕 (labSplitTimeTest R)) (-(ρ * frequency) / (2 * Real.pi)) from
      funext (labSplitTimeFactor_fourier R hρ)]
  exact (𝓕 (labSplitTimeTest R)).continuous.comp (by fun_prop)

/-- The physical time factor is an absolutely integrable oscillatory integral. -/
theorem labSplitTimeFactor_integrable (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (frequency : ℝ) :
    Integrable (fun s : ℝ => (timeBump R ρ s : ℂ) *
      Complex.exp (Complex.I * (↑(frequency * s) : ℂ))) := by
  have hs := labSplit_timeShape R hρ
  have hC : Continuous (timeBump R ρ) := (hs.1 0).continuous
  have hSupp : HasCompactSupport (timeBump R ρ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.2.1.trans Ioo_subset_Icc_self)
  have hm : Continuous (fun s : ℝ => (timeBump R ρ s : ℂ) *
      Complex.exp (Complex.I * (↑(frequency * s) : ℂ))) :=
    (Complex.continuous_ofReal.comp hC).mul (by fun_prop)
  refine (hC.integrable_of_hasCompactSupport hSupp).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
    Real.norm_of_nonneg (hs.2.2.1 s), le_refl]

/-- The physical time factor has modulus at most one by positivity and
normalization of the time bump. -/
theorem labSplitTimeFactor_norm_le_one (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (frequency : ℝ) :
    ‖labSplitTimeFactor R ρ frequency‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_real, mul_one]
  simp_rw [Real.norm_of_nonneg ((labSplit_timeShape R hρ).2.2.1 _)]
  exact (labSplit_timeShape R hρ).2.2.2

/-- The sixth-power decay constant in angular-frequency units. -/
def labSplitTimeDecayConstant (R : Smoothing) : ℝ :=
  (2 * Real.pi) ^ 6 * labSplitPureTimeConstant (labSplitTimeTest R)

theorem labSplitTimeDecayConstant_nonneg (R : Smoothing) : 0 ≤ labSplitTimeDecayConstant R :=
  mul_nonneg (by positivity) (labSplitPureTimeConstant_nonneg _)

/-- The time factor is bounded by a sixth-power envelope uniform in positive width. -/
theorem labSplitTimeFactor_decay (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (frequency : ℝ) :
    ‖labSplitTimeFactor R ρ frequency‖ ≤ labSplitTimeDecayConstant R / (1 + ρ * ‖frequency‖) ^ 6 := by
  let a : ℝ := 2 * Real.pi
  let ξ : ℝ := -(ρ * frequency) / a
  have ha : 0 < a := mul_pos two_pos Real.pi_pos
  have ha₁ : 1 ≤ a := by dsimp only [a]; linarith [Real.pi_gt_three]
  have hξ : a * ‖ξ‖ = ρ * ‖frequency‖ := by
    change a * ‖-(ρ * frequency) / a‖ = _
    rw [norm_div, norm_neg, norm_mul, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg ha.le, ← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne']
  have hscale : 1 + ρ * ‖frequency‖ ≤ a * (1 + ‖ξ‖) := by
    rw [mul_add, mul_one, hξ]
    exact add_le_add ha₁ le_rfl
  have hhat : ‖labSplitTimeFactor R ρ frequency‖ * (1 + ‖ξ‖) ^ 6 ≤
      labSplitPureTimeConstant (labSplitTimeTest R) := by
    rw [labSplitTimeFactor_fourier R hρ]
    exact (le_div_iff₀ (by positivity : 0 < (1 + ‖ξ‖) ^ 6)).1
      (labSplitPureTime_fourier_le (labSplitTimeTest R) ξ)
  refine (le_div_iff₀ (by positivity)).2 ?_
  calc
    _ ≤ ‖labSplitTimeFactor R ρ frequency‖ * (a * (1 + ‖ξ‖)) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale 6) (norm_nonneg _)
    _ = a ^ 6 * (‖labSplitTimeFactor R ρ frequency‖ * (1 + ‖ξ‖) ^ 6) := by rw [mul_pow, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hhat (pow_nonneg ha.le _)

/-- The actual same-sign pure tensor before taking its L² class. -/
def labSplitTimePureKernel (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) (ρ σ : ℝ) (P : Space3 → Space3 → ℂ)
    (p : Space3 × Space3) : ℂ :=
  labSplitY c h j p.1 i * labSplitY c h j' p.2 i' *
    labSplitTimeFactor R ρ (σ * (‖p.1‖ + ‖p.2‖)) * P p.1 p.2

/-- Each ordinary coefficient is real, so conjugating it leaves the kernel factor unchanged. -/
theorem labSplitTimeY_conj (c : Constants) (h : Mat3) (j : Index) (k : Space3) (i : Component) :
    conj (labSplitY c h j k i) = labSplitY c h j k i := by
  cases i <;> simp [labSplitY]

variable {c : Constants} {R : Smoothing} {h : Mat3} {j j' : Index} {i i' : Component}
variable {ρ σ : ℝ} {P : Space3 → Space3 → ℂ}

theorem labSplitTimePureKernel_measurable (hρ : 0 < ρ)
    (hP : Measurable (fun p : Space3 × Space3 => P p.1 p.2)) :
    Measurable (labSplitTimePureKernel c R h j j' i i' ρ σ P) := by
  have hFirst : Measurable (fun p : Space3 × Space3 => labSplitY c h j p.1 i) :=
    (labSplitY_measurable c h j i).comp measurable_fst
  have hSecond : Measurable (fun p : Space3 × Space3 => labSplitY c h j' p.2 i') :=
    (labSplitY_measurable c h j' i').comp measurable_snd
  have hEnergy : Continuous (fun p : Space3 × Space3 => σ * (‖p.1‖ + ‖p.2‖)) := by fun_prop
  have hT := (labSplitTimeFactor_continuous R hρ).measurable.comp hEnergy.measurable
  change Measurable (fun p : Space3 × Space3 => labSplitTimePureKernel c R h j j' i i' ρ σ P p)
  simpa only [labSplitTimePureKernel, Pi.mul_def, Function.comp_apply] using
    ((hFirst.mul hSecond).mul hT).mul hP

private def timeLegConstant (c : Constants) : ℝ := (labSplitY_norm_le c).choose

/-- The common pure-tensor constant depends only on the fixed constants and
time profile. -/
def labSplitTimePureConstant (c : Constants) (R : Smoothing) : ℝ :=
  labSplitPureConstant * (timeLegConstant c ^ 2 * labSplitTimeDecayConstant R)

theorem labSplitTimePureConstant_nonneg (c : Constants) (R : Smoothing) :
    0 ≤ labSplitTimePureConstant c R :=
  mul_nonneg labSplitPureConstant_nonneg
    (mul_nonneg (sq_nonneg _) (labSplitTimeDecayConstant_nonneg R))

/-- The same-sign tensor with the prescribed time bump is in L² of product
Lebesgue measure. The inverse fourth-power price is uniform in sign, metric,
indices and the measurable multiplier of modulus at most one. -/
theorem labSplitTimePure_estimate (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)
    (hP : Measurable (fun p : Space3 × Space3 => P p.1 p.2)) (hP_le : ∀ k l, ‖P k l‖ ≤ 1) :
    ∃ hK : MemLp (labSplitTimePureKernel c R h j j' i i' ρ σ P) 2 volume,
      ‖hK.toLp (labSplitTimePureKernel c R h j j' i i' ρ σ P)‖ ≤
        labSplitTimePureConstant c R / ρ ^ 4 := by
  let B := timeLegConstant c
  have hB : 0 ≤ B := (labSplitY_norm_le c).choose_spec.1
  have hleg := (labSplitY_norm_le c).choose_spec.2 h hh hclose
  have hT := labSplitTimeDecayConstant_nonneg R
  refine labSplitPure_estimate hρ (mul_nonneg (sq_nonneg B) hT)
    (labSplitTimePureKernel_measurable hρ hP).aemeasurable ?_
  refine ae_of_all _ fun p => ?_
  have hσ' : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hEnergy : ‖σ * (‖p.1‖ + ‖p.2‖)‖ = ‖p.1‖ + ‖p.2‖ := by
    rw [norm_mul, hσ', one_mul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have htime := labSplitTimeFactor_decay R hρ (σ * (‖p.1‖ + ‖p.2‖))
  rw [hEnergy] at htime
  simp only [labSplitTimePureKernel, norm_mul]
  calc
    _ ≤ ‖labSplitY c h j p.1 i‖ * ‖labSplitY c h j' p.2 i'‖ *
        ‖labSplitTimeFactor R ρ (σ * (‖p.1‖ + ‖p.2‖))‖ :=
      mul_le_of_le_one_right (by positivity) (hP_le p.1 p.2)
    _ ≤ ((B * Real.sqrt ‖p.1‖) * (B * Real.sqrt ‖p.2‖)) *
        (labSplitTimeDecayConstant R / (1 + ρ * (‖p.1‖ + ‖p.2‖)) ^ 6) :=
      mul_le_mul (mul_le_mul (hleg j p.1 i) (hleg j' p.2 i') (norm_nonneg _)
        (mul_nonneg hB (Real.sqrt_nonneg _))) htime (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (norm_nonneg p.1)]
      ring

end QG.Scalar.Fields
