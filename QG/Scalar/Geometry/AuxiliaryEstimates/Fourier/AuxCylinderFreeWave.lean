import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxDevelopedSourceBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The signed flat wave propagator on the same shifted Fourier cylinder
as the physical carrier. The value increment is priced separately. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private def waveSine (r t : ℝ) : ℝ := t * Real.sinc (r * t)

private theorem mul_waveSine (r t : ℝ) : r * waveSine r t = Real.sin (r * t) := by
  by_cases h : r * t = 0
  · rw [waveSine, ← mul_assoc, h]
    simp
  · rw [waveSine, ← mul_assoc, Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]

private theorem waveSine_hasDerivAt (r t : ℝ) :
    HasDerivAt (waveSine r) (Real.cos (r * t)) t := by
  by_cases hr : r = 0
  · subst r
    rw [show waveSine 0 = id by ext s; simp [waveSine]]
    simpa using hasDerivAt_id t
  have h (s : ℝ) : waveSine r s = Real.sin (r * s) / r := by
    apply (eq_div_iff hr).mpr
    rw [mul_comm, mul_waveSine]
  rw [funext h]
  simpa [hr] using (((hasDerivAt_id' t).const_mul r).sin).div_const r

/-- The Fourier coefficient of the flat solution at either signed time. -/
def cylinderFreeValue (Q t : ℝ) (a v : ModeDensity) : ModeDensity := fun l k =>
  let r := ‖shiftedFrequency Q l k‖
  (Real.cos (r * t) : ℂ) * a l k + (waveSine r t : ℂ) * v l k

/-- The Fourier coefficient of the signed flat solution's time derivative. -/
def cylinderFreeVelocity (Q t : ℝ) (a v : ModeDensity) : ModeDensity := fun l k =>
  let r := ‖shiftedFrequency Q l k‖
  (-((r * Real.sin (r * t) : ℝ) : ℂ)) * a l k + (Real.cos (r * t) : ℂ) * v l k

/-- The radial multiplier giving the squared sum of the physical spatial rates. -/
def cylinderRadialRate (Q : ℝ) (a : ModeDensity) : ModeDensity := fun l k =>
  (‖shiftedFrequency Q l k‖ : ℂ) * a l k

/-- The increment has zero initial value, even when the initial value is
only kept in weighted Fourier L¹. -/
def cylinderFreeIncrement (Q t : ℝ) (a v : ModeDensity) : ModeDensity := fun l k =>
  cylinderFreeValue Q t a v l k - a l k

@[simp] theorem cylinderFreeValue_zero (Q : ℝ) (a v : ModeDensity) :
    cylinderFreeValue Q 0 a v = a := by
  funext l k
  simp [cylinderFreeValue, waveSine]

@[simp] theorem cylinderFreeVelocity_zero (Q : ℝ) (a v : ModeDensity) :
    cylinderFreeVelocity Q 0 a v = v := by
  funext l k
  simp [cylinderFreeVelocity]

theorem cylinderFreeValue_hasDerivAt (Q t : ℝ) (a v : ModeDensity) (l : ℤ) (k : Space3) :
    HasDerivAt (fun s => cylinderFreeValue Q s a v l k) (cylinderFreeVelocity Q t a v l k) t := by
  let r := ‖shiftedFrequency Q l k‖
  have hc := (((hasDerivAt_id' t).const_mul r).cos).ofReal_comp.mul_const (a l k)
  have hs := (waveSine_hasDerivAt r t).ofReal_comp.mul_const (v l k)
  exact (hc.add hs).congr_deriv (by
    simp only [cylinderFreeVelocity, Complex.ofReal_mul, Complex.ofReal_neg, r]
    push_cast
    ring)

theorem cylinderFreeVelocity_hasDerivAt (Q t : ℝ) (a v : ModeDensity) (l : ℤ) (k : Space3) :
    HasDerivAt (fun s => cylinderFreeVelocity Q s a v l k)
      (-((‖shiftedFrequency Q l k‖ ^ 2 : ℝ) : ℂ) * cylinderFreeValue Q t a v l k) t := by
  let r := ‖shiftedFrequency Q l k‖
  have hs := (((((hasDerivAt_id' t).const_mul r).sin).const_mul r).ofReal_comp.neg).mul_const (a l k)
  have hc := (((hasDerivAt_id' t).const_mul r).cos).ofReal_comp.mul_const (v l k)
  refine (hs.add hc).congr_deriv ?_
  change _ = -((r ^ 2 : ℝ) : ℂ) * ((Real.cos (r * t) : ℂ) * a l k + (waveSine r t : ℂ) * v l k)
  have he : Real.sin (r * t) = r * waveSine r t := (mul_waveSine r t).symm
  rw [he]
  push_cast
  ring

/-- The velocity and physical gradient have their exact initial energy at
every mode. The identity is uniform in the carrier frequency and time sign. -/
theorem cylinderFree_energy (Q t : ℝ) (a v : ModeDensity) (l : ℤ) (k : Space3) :
    ‖cylinderFreeVelocity Q t a v l k‖ ^ 2 +
        ‖cylinderRadialRate Q (cylinderFreeValue Q t a v) l k‖ ^ 2 =
      ‖v l k‖ ^ 2 + ‖cylinderRadialRate Q a l k‖ ^ 2 := by
  let r := ‖shiftedFrequency Q l k‖
  let C := Real.cos (r * t)
  let S := Real.sin (r * t)
  let X := cylinderRadialRate Q a l k
  have hv : cylinderFreeVelocity Q t a v l k = (C : ℂ) * v l k - (S : ℂ) * X := by
    simp only [cylinderFreeVelocity, cylinderRadialRate, Complex.ofReal_mul, r, C, S, X]
    ring
  have ha : cylinderRadialRate Q (cylinderFreeValue Q t a v) l k =
      (C : ℂ) * X + (S : ℂ) * v l k := by
    change (r : ℂ) * ((C : ℂ) * a l k + (waveSine r t : ℂ) * v l k) = _
    rw [show S = r * waveSine r t from (mul_waveSine r t).symm]
    push_cast
    dsimp [X, cylinderRadialRate, r]
    ring
  rw [hv, ha]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  linear_combination ((v l k).re ^ 2 + (v l k).im ^ 2 + X.re ^ 2 + X.im ^ 2) * h

/-- No unweighted norm of the flat initial value enters the increment bound. -/
theorem cylinderFreeIncrement_norm_le (Q t : ℝ) (a v : ModeDensity) (l : ℤ) (k : Space3) :
    ‖cylinderFreeIncrement Q t a v l k‖ ≤
      |t| * (‖cylinderRadialRate Q a l k‖ + ‖v l k‖) := by
  let r := ‖shiftedFrequency Q l k‖
  have hr : 0 ≤ r := norm_nonneg _
  have hc : |Real.cos (r * t) - 1| ≤ r * |t| := by
    simpa [abs_mul, abs_of_nonneg hr] using Real.abs_cos_sub_cos_le (r * t) 0
  have hs : |waveSine r t| ≤ |t| := by
    rw [waveSine, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
  have he : cylinderFreeIncrement Q t a v l k =
      ((Real.cos (r * t) - 1 : ℝ) : ℂ) * a l k + (waveSine r t : ℂ) * v l k := by
    dsimp [cylinderFreeIncrement, cylinderFreeValue, r]
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, cylinderRadialRate]
  have h := add_le_add
    (mul_le_mul_of_nonneg_right hc (norm_nonneg (a l k)))
    (mul_le_mul_of_nonneg_right hs (norm_nonneg (v l k)))
  rw [abs_of_nonneg hr]
  exact h.trans_eq (by ring)

/-- The sine-over-frequency multiplier, with its continuous value at zero
shifted frequency. -/
def cylinderSineMultiplier (Q t : ℝ) (p : PhaseFrequency) : ℂ :=
  (waveSine ‖shiftedFrequency Q p.1 p.2‖ t : ℂ)

/-- The divergence-form Duhamel propagator gains the modulated derivative
uniformly, including at shifted frequencies equal to zero. -/
theorem norm_cylinderSineMultiplier_mul_auxModeMultiplier_le (Q t : ℝ) (i : Axis)
    (p : PhaseFrequency) :
    ‖cylinderSineMultiplier Q t p * auxModeMultiplier Q i p.1 p.2‖ ≤ 1 := by
  let r := ‖shiftedFrequency Q p.1 p.2‖
  have hr : 0 ≤ r := norm_nonneg _
  rw [cylinderSineMultiplier, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change |waveSine r t| * ‖auxModeMultiplier Q i p.1 p.2‖ ≤ 1
  calc
    _ ≤ |waveSine r t| * r :=
      mul_le_mul_of_nonneg_left (norm_auxModeMultiplier_le Q i p.1 p.2) (abs_nonneg _)
    _ = |Real.sin (r * t)| := by
      rw [← congrArg abs (mul_waveSine r t), abs_mul, abs_of_nonneg hr, mul_comm]
    _ ≤ 1 := Real.abs_sin_le_one _

/-- Undifferentiated forcing may be measured with the inverse Japanese
bracket of the shifted frequency, on either side of zero time. -/
theorem norm_cylinderSineMultiplier_mul_shiftedBracket_le (Q t : ℝ) (p : PhaseFrequency) :
    ‖cylinderSineMultiplier Q t p‖ * bracket (shiftedFrequency Q p.1 p.2) ≤ 1 + |t| := by
  let r := ‖shiftedFrequency Q p.1 p.2‖
  have hr : 0 ≤ r := norm_nonneg _
  have htime : |waveSine r t| ≤ |t| := by
    rw [waveSine, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)
  have hrad : |waveSine r t| * r ≤ 1 := by
    rw [mul_comm, ← abs_of_nonneg hr, ← abs_mul]
    simpa only [abs_of_nonneg hr] using
      ((congrArg abs (mul_waveSine r t)).le.trans (Real.abs_sin_le_one _))
  have hbr : bracket (shiftedFrequency Q p.1 p.2) ≤ 1 + r := by
    apply Real.sqrt_le_left (by positivity) |>.2
    change 1 + r ^ 2 ≤ (1 + r) ^ 2
    nlinarith
  rw [cylinderSineMultiplier, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |waveSine r t| * (1 + r) := mul_le_mul_of_nonneg_left hbr (abs_nonneg _)
    _ ≤ _ := by rw [mul_add, mul_one, add_comm 1 |t|]; exact add_le_add htime hrad


/-- The signed Duhamel formula at a Fourier frequency, including the
resonant zero frequency, for a differentiable forced trajectory. -/
theorem cylinderValue_eq_duhamel (Q t : ℝ) (p : PhaseFrequency)
    (u v F : ℝ → ℂ)
    (hu : ∀ s ∈ Set.uIcc 0 t, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt v (-((‖shiftedFrequency Q p.1 p.2‖ ^ 2 : ℝ) : ℂ) * u s + F s) s)
    (hF : ContinuousOn F (Set.uIcc 0 t)) :
    u t = cylinderFreeValue Q t (fun _ _ => u 0) (fun _ _ => v 0) p.1 p.2 +
      ∫ s in 0..t, cylinderSineMultiplier Q (t - s) p * F s := by
  let r := ‖shiftedFrequency Q p.1 p.2‖
  let A (s : ℝ) := (Real.cos (r * (t-s)) : ℂ) * u s + (waveSine r (t-s) : ℂ) * v s
  have hd (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      HasDerivAt A ((waveSine r (t-s) : ℂ) * F s) s := by
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
      exact (hasDerivAt_const s t).fun_sub (hasDerivAt_id' s) |>.congr_deriv (by norm_num)
    have hc := ((hsub.const_mul r).cos).ofReal_comp
    have hw := ((waveSine_hasDerivAt r (t-s)).comp s hsub).ofReal_comp
    have hsin : Real.sin (r * (t-s)) = r * waveSine r (t-s) := (mul_waveSine _ _).symm
    refine ((hc.mul (hu s hs)).add (hw.mul (hv s hs))).congr_deriv ?_
    dsimp only [r] at hsin ⊢
    rw [hsin]
    simp only [Function.comp_apply]
    push_cast
    ring
  have hw : Continuous (fun s => (waveSine r (t-s) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_id.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).comp
        (continuous_const.sub continuous_id))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hw.continuousOn.mul hF).intervalIntegrable)
  have he : cylinderFreeValue Q t (fun _ _ => u 0) (fun _ _ => v 0) p.1 p.2 = A 0 := by
    simp [cylinderFreeValue, A, r]
  rw [he]
  change u t = A 0 + ∫ s in 0..t, (waveSine r (t-s) : ℂ) * F s
  rw [ht]
  simp [A, waveSine]


private def cylinderRadialBound (Q : ℝ) (n : ℕ) : ℝ := (1 + |Q|) * n

private theorem norm_shiftedFrequency_le_cut (Q : ℝ) {n : ℕ} {p : PhaseFrequency}
    (hp : p ∈ cylinderCutSet n) : ‖shiftedFrequency Q p.1 p.2‖ ≤ cylinderRadialBound Q n := by
  have hk : ‖p.2‖ ≤ n := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
  have hl : |(p.1 : ℝ)| ≤ n := hp.1
  calc
    _ ≤ ‖p.2‖ + ‖(Q * (p.1 : ℝ)) • axis 2‖ := norm_add_le _ _
    _ ≤ n + |Q| * n := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, show ‖axis (2 : Axis)‖ = 1 by simp [axis], mul_one]
      exact add_le_add hk (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    _ = _ := by simp [cylinderRadialBound, add_mul]

private def cutRadialSymbol (Q : ℝ) (n : ℕ) (f : ℝ → ℝ) : PhaseFrequency → ℂ :=
  (cylinderCutSet n).indicator fun p => (f ‖shiftedFrequency Q p.1 p.2‖ : ℂ)

private def cutRadialOperator (Q : ℝ) (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ r ∈ Set.Icc 0 (cylinderRadialBound Q n), |f r| ≤ C) :
    CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderMultiplier (w := cutRadialSymbol Q n f) (by
    apply Measurable.indicator _ (cylinderCutSet_measurable n)
    apply measurable_from_prod_countable_right
    intro l
    exact Complex.continuous_ofReal.measurable.comp
      (hf.measurable.comp (show Continuous (fun k => ‖shiftedFrequency Q l k‖) by
        unfold shiftedFrequency
        fun_prop).measurable))
    (fun p => by
      classical
      by_cases hp : p ∈ cylinderCutSet n
      · simpa [cutRadialSymbol, hp] using h _ ⟨norm_nonneg _, norm_shiftedFrequency_le_cut Q hp⟩
      · simpa [cutRadialSymbol, hp] using hC)

private theorem cutRadialOperator_ae (Q : ℝ) (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ r ∈ Set.Icc 0 (cylinderRadialBound Q n), |f r| ≤ C)
    (v : CylinderL2) :
    ⇑(cutRadialOperator Q n f hf hC h v) =ᵐ[phaseFrequencyMeasure]
      fun p => cutRadialSymbol Q n f p * v p := cylinderMultiplier_ae _ _ _

private theorem hasDerivAt_cutRadialOperator (Q : ℝ) (n : ℕ)
    (f g h : ℝ → ℝ → ℝ) (L t : ℝ) (hL : 0 ≤ L)
    (A B : ℝ → CylinderL2 →L[ℂ] CylinderL2)
    (hA : ∀ x v, ⇑(A x v) =ᵐ[phaseFrequencyMeasure] fun p => cutRadialSymbol Q n (f x) p * v p)
    (hB : ∀ x v, ⇑(B x v) =ᵐ[phaseFrequencyMeasure] fun p => cutRadialSymbol Q n (g x) p * v p)
    (hf : ∀ r x, HasDerivAt (fun y => f y r) (g x r) x)
    (hg : ∀ r x, HasDerivAt (fun y => g y r) (h x r) x)
    (hh : ∀ r ∈ Set.Icc 0 (cylinderRadialBound Q n), ∀ x, |h x r| ≤ L) :
    HasDerivAt A (B t) t := by
  apply hasDerivAt_cylinderMultiplier_of_symbol A B
    (fun x => cutRadialSymbol Q n (f x)) (fun x => cutRadialSymbol Q n (g x))
    (fun x => cutRadialSymbol Q n (h x)) L t hA hB
  · intro p x
    classical
    by_cases hp : p ∈ cylinderCutSet n
    · simpa only [cutRadialSymbol, Set.indicator_of_mem hp] using (hf ‖shiftedFrequency Q p.1 p.2‖ x).ofReal_comp
    · simpa only [cutRadialSymbol, Set.indicator_of_notMem hp] using hasDerivAt_const x (0 : ℂ)
  · intro p x
    classical
    by_cases hp : p ∈ cylinderCutSet n
    · simpa only [cutRadialSymbol, Set.indicator_of_mem hp] using (hg ‖shiftedFrequency Q p.1 p.2‖ x).ofReal_comp
    · simpa only [cutRadialSymbol, Set.indicator_of_notMem hp] using hasDerivAt_const x (0 : ℂ)
  · intro p x
    classical
    by_cases hp : p ∈ cylinderCutSet n
    · simpa [cutRadialSymbol, hp] using
        hh _ ⟨norm_nonneg _, norm_shiftedFrequency_le_cut Q hp⟩ x
    · simpa [cutRadialSymbol, hp] using hL

private theorem waveSine_abs_le (r t : ℝ) : |waveSine r t| ≤ |t| := by
  rw [waveSine, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

private theorem waveSine_continuous_frequency (t : ℝ) : Continuous fun r => waveSine r t :=
  continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const))

/-- The bounded sine-over-frequency propagator on the original cutoff. -/
def cylinderCutWaveSine (Q : ℝ) (n : ℕ) (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cutRadialOperator Q n (fun r => waveSine r t) (waveSine_continuous_frequency t)
    (abs_nonneg t) (fun r _ => waveSine_abs_le r t)

/-- The bounded cosine propagator on the original cutoff. -/
def cylinderCutWaveCos (Q : ℝ) (n : ℕ) (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cutRadialOperator Q n (fun r => Real.cos (r * t)) (by fun_prop)
    zero_le_one (fun r _ => Real.abs_cos_le_one (r*t))

private def cylinderCutWaveCosRate (Q : ℝ) (n : ℕ) (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cutRadialOperator Q n (fun r => -(r * Real.sin (r * t))) (by fun_prop) (C := cylinderRadialBound Q n)
    (by unfold cylinderRadialBound; positivity) (fun r hr => by
      rw [abs_neg, abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_right hr.1 (Real.abs_sin_le_one _)).trans hr.2)

/-- The squared shifted frequency on the bounded cutoff. -/
def cylinderCutWaveFrequencySq (Q : ℝ) (n : ℕ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cutRadialOperator Q n (fun r => r ^ 2) (by fun_prop)
    (sq_nonneg _) (fun r hr => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hr.1 hr.2 _)

theorem cylinderCutWaveSine_hasDerivAt (Q : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (cylinderCutWaveSine Q n) (cylinderCutWaveCos Q n t) t := by
  apply hasDerivAt_cutRadialOperator Q n (fun x r => waveSine r x) (fun x r => Real.cos (r*x))
    (fun x r => -(r * Real.sin (r*x))) (cylinderRadialBound Q n) t
    (by unfold cylinderRadialBound; positivity)
  · intro x v
    exact cutRadialOperator_ae _ _ _ _ _ _ v
  · intro x v
    exact cutRadialOperator_ae _ _ _ _ _ _ v
  · exact waveSine_hasDerivAt
  · intro r x
    simpa [mul_comm] using (((hasDerivAt_id' x).const_mul r).cos)
  · intro r hr x
    rw [abs_neg, abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 (Real.abs_sin_le_one _)).trans hr.2

private theorem cylinderCutWaveCos_hasDerivAt (Q : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (cylinderCutWaveCos Q n) (cylinderCutWaveCosRate Q n t) t := by
  apply hasDerivAt_cutRadialOperator Q n (fun x r => Real.cos (r*x))
    (fun x r => -(r * Real.sin (r*x))) (fun x r => -(r^2 * Real.cos (r*x)))
    (cylinderRadialBound Q n ^ 2) t (sq_nonneg _)
  · intro x v
    exact cutRadialOperator_ae _ _ _ _ _ _ v
  · intro x v
    exact cutRadialOperator_ae _ _ _ _ _ _ v
  · intro r x
    simpa [mul_comm] using (((hasDerivAt_id' x).const_mul r).cos)
  · intro r x
    convert ((((hasDerivAt_id' x).const_mul r).sin).const_mul r).neg using 1
    ring
  · intro r hr x
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_of_le_one_right (sq_nonneg r) (Real.abs_cos_le_one _)).trans
      (pow_le_pow_left₀ hr.1 hr.2 _)


theorem cylinderCutWaveSine_ae (Q : ℝ) (n : ℕ) (t : ℝ) (v : CylinderL2) :
    ⇑(cylinderCutWaveSine Q n t v) =ᵐ[phaseFrequencyMeasure]
      fun p => cutRadialSymbol Q n (fun r => waveSine r t) p * v p :=
  cutRadialOperator_ae _ _ _ _ _ _ v

theorem cylinderCutWaveSine_ae_cut (Q : ℝ) (n : ℕ) (t : ℝ) (f : CylinderL2) :
    ⇑(cylinderCutWaveSine Q n t f) =ᵐ[phaseFrequencyMeasure]
      fun p => cylinderSineMultiplier Q t p * cylinderCut n f p := by
  filter_upwards [cylinderCutWaveSine_ae Q n t f, cylinderCut_ae n f] with p hp hf
  classical
  rw [hp, hf]
  by_cases h : p ∈ cylinderCutSet n <;> simp [cutRadialSymbol, cylinderSineMultiplier, h]

private theorem cylinderCutWaveCos_ae (Q : ℝ) (n : ℕ) (t : ℝ) (v : CylinderL2) :
    ⇑(cylinderCutWaveCos Q n t v) =ᵐ[phaseFrequencyMeasure]
      fun p => cutRadialSymbol Q n (fun r => Real.cos (r*t)) p * v p :=
  cutRadialOperator_ae _ _ _ _ _ _ v

private theorem cylinderCutWaveCosRate_ae (Q : ℝ) (n : ℕ) (t : ℝ) (v : CylinderL2) :
    ⇑(cylinderCutWaveCosRate Q n t v) =ᵐ[phaseFrequencyMeasure]
      fun p => cutRadialSymbol Q n (fun r => -(r * Real.sin (r*t))) p * v p :=
  cutRadialOperator_ae _ _ _ _ _ _ v

theorem cylinderCutWaveFrequencySq_ae (Q : ℝ) (n : ℕ) (v : CylinderL2) :
    ⇑(cylinderCutWaveFrequencySq Q n v) =ᵐ[phaseFrequencyMeasure]
      fun p => cutRadialSymbol Q n (fun r => r^2) p * v p :=
  cutRadialOperator_ae _ _ _ _ _ _ v

private theorem cylinderCutWaveCosRate_apply (Q : ℝ) (n : ℕ) (t : ℝ) (v : CylinderL2) :
    cylinderCutWaveCosRate Q n t v =
      -cylinderCutWaveSine Q n t (cylinderCutWaveFrequencySq Q n v) := by
  apply Lp.ext
  have hC := cylinderCutWaveCosRate_ae Q n t v
  have hS := cylinderCutWaveSine_ae Q n t (cylinderCutWaveFrequencySq Q n v)
  have hR := cylinderCutWaveFrequencySq_ae Q n v
  filter_upwards [hC, hS, hR, Lp.coeFn_neg (cylinderCutWaveSine Q n t (cylinderCutWaveFrequencySq Q n v))]
    with p hc hs hr hn
  classical
  rw [hc, hn, Pi.neg_apply, hs, hr]
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [cutRadialSymbol, Set.indicator_of_mem hp]
    rw [← mul_waveSine ‖shiftedFrequency Q p.1 p.2‖ t]
    push_cast
    ring
  · simp [cutRadialSymbol, hp]

@[simp] theorem cylinderCutWaveCos_zero (Q : ℝ) (n : ℕ) (v : CylinderL2) :
    cylinderCutWaveCos Q n 0 v = cylinderCut n v := by
  apply Lp.ext
  have hC := cylinderCutWaveCos_ae Q n 0 v
  filter_upwards [hC, cylinderCut_ae n v] with p hc hp
  rw [hc, hp]
  classical
  by_cases h : p ∈ cylinderCutSet n <;> simp [cutRadialSymbol, h]

@[simp] theorem cylinderCutWaveSine_zero (Q : ℝ) (n : ℕ) (v : CylinderL2) :
    cylinderCutWaveSine Q n 0 v = 0 := by
  apply Lp.ext
  have hS := cylinderCutWaveSine_ae Q n 0 v
  filter_upwards [hS, Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure] with p hs hp
  rw [hs, hp, Pi.zero_apply]
  simp [cutRadialSymbol, waveSine]

/-- Signed Duhamel in the actual projected Hilbert space. The derivative
assumptions and the equality are in L², with no pointwise-in-frequency
differentiation of an L² trajectory. -/
theorem cylinderCutValue_eq_duhamel (Q : ℝ) (n : ℕ) (t : ℝ)
    (u v F : ℝ → CylinderL2) (hproj : cylinderCut n (u t) = u t)
    (hu : ∀ s ∈ Set.uIcc 0 t, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : ContinuousOn F (Set.uIcc 0 t)) :
    u t = cylinderCutWaveCos Q n t (u 0) + cylinderCutWaveSine Q n t (v 0) +
      ∫ s in 0..t, cylinderCutWaveSine Q n (t - s) (F s) := by
  let C := cylinderCutWaveCos Q n
  let S := cylinderCutWaveSine Q n
  let R := ContinuousLinearMap.restrictScalarsL ℂ (E := CylinderL2) (F := CylinderL2) ℝ ℝ
  let K (s : ℝ) := C (t-s) (u s) + S (t-s) (v s)
  have hd (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      HasDerivAt K (S (t-s) (F s)) s := by
    have hsub : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
      exact (hasDerivAt_const s t).fun_sub (hasDerivAt_id' s) |>.congr_deriv (by norm_num)
    have hc := R.hasFDerivAt.comp_hasDerivAt s ((cylinderCutWaveCos_hasDerivAt Q n (t-s)).scomp s hsub)
    have hsin := R.hasFDerivAt.comp_hasDerivAt s ((cylinderCutWaveSine_hasDerivAt Q n (t-s)).scomp s hsub)
    refine ((hc.clm_apply (hu s hs)).fun_add (hsin.clm_apply (hv s hs))).congr_deriv ?_
    change ((-1 : ℝ) • cylinderCutWaveCosRate Q n (t-s)) (u s) + C (t-s) (v s) +
      (((-1 : ℝ) • C (t-s)) (v s) + S (t-s) (-cylinderCutWaveFrequencySq Q n (u s) + F s)) = _
    simp only [smul_apply, neg_smul, one_smul,
      cylinderCutWaveCosRate_apply, neg_neg, map_add, map_neg]
    abel
  have hS : Continuous S := continuous_iff_continuousAt.mpr fun s =>
    (cylinderCutWaveSine_hasDerivAt Q n s).continuousAt
  have hI : ContinuousOn (fun s => S (t-s) (F s)) (Set.uIcc 0 t) := by
    have hR : Continuous fun s => R (S (t-s)) :=
      R.continuous.comp (hS.comp (continuous_const.sub continuous_id))
    exact hR.continuousOn.clm_apply hF
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI.intervalIntegrable
  have hK : K t = u t := by simp [K, C, S, hproj]
  rw [h, hK]
  simp only [K, C, S, sub_zero, add_sub_cancel]

/-- Applying the projected propagator to a projected divergence has norm at
most the input norm in every nonnegative measurable Fourier weight. -/
theorem eLpNorm_cylinderCutWaveSine_derivative_le (Q : ℝ) (n : ℕ) (t : ℝ) (i : Axis)
    (w : PhaseFrequency → ℂ) (hw : Measurable w) (v : CylinderL2) :
    eLpNorm (fun p => w p * cylinderCutWaveSine Q n t (cylinderCutDerivative Q n i v) p)
        2 phaseFrequencyMeasure ≤ eLpNorm (fun p => w p * v p) 2 phaseFrequencyMeasure := by
  have hS := cylinderCutWaveSine_ae Q n t (cylinderCutDerivative Q n i v)
  apply eLpNorm_mono_ae (hw.mul (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
  filter_upwards [hS, cylinderCutDerivative_ae Q n i v] with p hs hd
  change ‖w p * cylinderCutWaveSine Q n t (cylinderCutDerivative Q n i v) p‖ ≤ ‖w p * v p‖
  rw [hs, hd]
  classical
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [cutRadialSymbol, Set.indicator_of_mem hp]
    have h := norm_cylinderSineMultiplier_mul_auxModeMultiplier_le Q t i p
    change ‖(waveSine ‖shiftedFrequency Q p.1 p.2‖ t : ℂ) *
      auxModeMultiplier Q i p.1 p.2‖ ≤ 1 at h
    rw [← mul_assoc ((waveSine ‖shiftedFrequency Q p.1 p.2‖ t : ℝ) : ℂ), norm_mul, norm_mul, norm_mul]
    rw [norm_mul] at h ⊢
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg (v p)) h) (norm_nonneg (w p))
  · simp [cutRadialSymbol, hp]
    positivity

/-- The projected sine kernel prices an undifferentiated force in the
inverse shifted bracket at every measurable envelope weight. -/
theorem eLpNorm_cylinderCutWaveSine_le (Q : ℝ) (n : ℕ) (t : ℝ)
    (w : PhaseFrequency → ℂ) (hw : Measurable w) (v : CylinderL2) :
    eLpNorm (fun p => w p * cylinderCutWaveSine Q n t v p) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (1 + |t|) *
        eLpNorm (fun p => w p * ((bracket (shiftedFrequency Q p.1 p.2) : ℂ)⁻¹ * v p))
          2 phaseFrequencyMeasure := by
  have ht : 0 ≤ 1 + |t| := by positivity
  rw [show ENNReal.ofReal (1 + |t|) = ‖(1 + |t| : ℝ)‖ₑ by
    rw [← ofReal_norm, Real.norm_of_nonneg ht], ← eLpNorm_const_smul (1 + |t|)]
  apply eLpNorm_mono_ae (hw.mul (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
  filter_upwards [cylinderCutWaveSine_ae_cut Q n t v, cylinderCut_ae n v] with p hp hv
  change ‖w p * cylinderCutWaveSine Q n t v p‖ ≤
    ‖(1 + |t| : ℝ) • (w p * ((bracket (shiftedFrequency Q p.1 p.2) : ℂ)⁻¹ * v p))‖
  rw [hp, hv]
  classical
  by_cases h : p ∈ cylinderCutSet n
  · have hb := QG.Geometry.bracket_pos (shiftedFrequency Q p.1 p.2)
    have hs := norm_cylinderSineMultiplier_mul_shiftedBracket_le Q t p
    have hle : ‖cylinderSineMultiplier Q t p‖ ≤ (1 + |t|) *
        (bracket (shiftedFrequency Q p.1 p.2))⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hb).mpr hs
    simp only [Set.indicator_of_mem h, norm_mul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg ht]
    rw [show ‖ScalarModel.bracket (shiftedFrequency Q p.1 p.2)‖ =
      ScalarModel.bracket (shiftedFrequency Q p.1 p.2) from Real.norm_of_nonneg hb.le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
  · simp only [Set.indicator_of_notMem h, mul_zero, norm_zero, norm_nonneg]

/-- The squared radial multiplier is minus the sum of the three
projected modulated second derivatives. -/
theorem sum_cylinderCutDerivative_sq (Q : ℝ) (n : ℕ) (v : CylinderL2) :
    (∑ i : Axis, cylinderCutDerivative Q n i (cylinderCutDerivative Q n i v)) =
      -cylinderCutWaveFrequencySq Q n v := by
  let D := cylinderCutDerivative Q n
  have hD (i : Axis) := cylinderCutDerivative_ae Q n i v
  have hDD (i : Axis) := cylinderCutDerivative_ae Q n i (D i v)
  have hSum (s : Finset Axis) :
      ⇑(∑ i ∈ s, D i (D i v)) =ᵐ[phaseFrequencyMeasure] fun p => ∑ i ∈ s, D i (D i v) p := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (D i (D i v)) (∑ k ∈ s, D k (D k v)), ih] with p hp hq
      rw [hp, Pi.add_apply, hq]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hD, ae_all_iff.mpr hDD, hSum Finset.univ,
    Lp.coeFn_neg (cylinderCutWaveFrequencySq Q n v), cylinderCutWaveFrequencySq_ae Q n v]
    with p hd hdd hs hn hr
  rw [hs, hn, Pi.neg_apply, hr]
  classical
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [cutRadialSymbol, Set.indicator_of_mem hp]
    rw [EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hdd i, Set.indicator_of_mem hp, hd i, Set.indicator_of_mem hp, auxModeMultiplier_eq_shifted]
    push_cast
    calc
      _ = Complex.I ^ 2 * ((shiftedFrequency Q p.1 p.2 i : ℝ) : ℂ) ^ 2 * v p := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  · simp [cutRadialSymbol, hp]
    exact Finset.sum_eq_zero fun i _ => (hdd i).trans (Set.indicator_of_notMem hp _)
end QG.Scalar.Geometry.AuxiliaryPrice
