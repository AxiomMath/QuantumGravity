import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedColumnL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The explicit (3,3) coefficient of the positive localized
saturation guard. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

/-- The localized quadratic energy kernel before position averaging. -/
def trialLocalizedGram (g θ θ' : Space3 → ℝ)
    (k l : Space3) (d e : Component) : ℂ :=
  ∑ a, ∫ p, conj (trialLocalizedColumn g θ θ' a d p k) *
    trialLocalizedColumn g θ θ' a e p l

theorem trialLocalizedGram_conj (g θ θ' : Space3 → ℝ)
    (k l : Space3) (d e : Component) :
    conj (trialLocalizedGram g θ θ' k l d e) = trialLocalizedGram g θ θ' l k e d := by
  rw [trialLocalizedGram, map_sum, trialLocalizedGram]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [map_mul, starRingEnd_self_apply, mul_comm]

theorem trialLocalizedGram_measurable {g θ θ' : Space3 → ℝ}
    (hg : Measurable g) (hθ : Measurable θ) (hθ' : Measurable θ') (d e : Component) :
    Measurable (fun z : Space3 × Space3 => trialLocalizedGram g θ θ' z.1 z.2 d e) := by
  refine Finset.measurable_sum _ fun a _ => ?_
  have hd : Measurable (fun z : (Space3 × Space3) × Space3 =>
      trialLocalizedColumn g θ θ' a d z.2 z.1.1) := (trialLocalizedColumn_measurable hg hθ hθ' a d).comp
    (measurable_snd.prodMk measurable_fst.fst)
  have he : Measurable (fun z : (Space3 × Space3) × Space3 =>
      trialLocalizedColumn g θ θ' a e z.2 z.1.2) := (trialLocalizedColumn_measurable hg hθ hθ' a e).comp
    (measurable_snd.prodMk measurable_fst.snd)
  exact ((Complex.continuous_conj.measurable.comp hd).mul he).stronglyMeasurable.integral_prod_right'.measurable

theorem trialLocalizedGram_zero_left (g θ θ' : Space3 → ℝ)
    {k : Space3} (h : θ k = 0) (l : Space3) (d e : Component) :
    trialLocalizedGram g θ θ' k l d e = 0 := by
  simp [trialLocalizedGram, trialLocalizedColumn_input_support g θ θ' _ _ h]

theorem trialLocalizedGram_zero_right (g θ θ' : Space3 → ℝ)
    (k : Space3) {l : Space3} (h : θ l = 0) (d e : Component) :
    trialLocalizedGram g θ θ' k l d e = 0 := by
  simp [trialLocalizedGram, trialLocalizedColumn_input_support g θ θ' _ _ h]

/-- The three incoming and three outgoing slots of the term
`β |u(b)|² e(K_b x)²`. In the momentum density the factor from the
unlocalized Fourier pair cancels the factor from position averaging.
The square-root one-leg factors convert amplitude to energy variables. -/
def trialLocalizedGuardCoeff (c : Constants) (β : ℝ) (g θ θ' : Space3 → ℝ)
    (k l : Shell 3) (d e : Spins 3) : ℂ :=
  (β : ℂ) * (if d 0 = e 0 then (θ (k 0) * θ (l 0) : ℝ) else 0) *
    trialLocalizedGram g θ θ' (k 1) (l 1) (d 1) (e 1) *
    trialLocalizedGram g θ θ' (k 2) (l 2) (d 2) (e 2) *
    ∏ i, (Real.sqrt (c.hbar * ‖k i‖) * Real.sqrt (c.hbar * ‖l i‖) : ℝ)

theorem trialLocalizedGuardCoeff_conj (c : Constants) (β : ℝ) (g θ θ' : Space3 → ℝ)
    (k l : Shell 3) (d e : Spins 3) :
    conj (trialLocalizedGuardCoeff c β g θ θ' k l d e) =
      trialLocalizedGuardCoeff c β g θ θ' l k e d := by
  have h₀ : (if d 0 = e 0 then θ (k 0) * θ (l 0) else 0) =
      (if e 0 = d 0 then θ (l 0) * θ (k 0) else 0) := by
    by_cases hh : d 0 = e 0 <;> simp [hh, eq_comm, mul_comm]
  have hₛ : (∏ i : Fin 3, Real.sqrt (c.hbar * ‖k i‖) * Real.sqrt (c.hbar * ‖l i‖)) =
      ∏ i : Fin 3, Real.sqrt (c.hbar * ‖l i‖) * Real.sqrt (c.hbar * ‖k i‖) :=
    Finset.prod_congr rfl fun _ _ => mul_comm _ _
  simp only [trialLocalizedGuardCoeff, map_mul, Complex.conj_ofReal,
    trialLocalizedGram_conj, h₀, hₛ]

theorem trialLocalizedGuardCoeff_support (c : Constants) (β : ℝ) (g θ θ' : Space3 → ℝ)
    (k l : Shell 3) (d e : Spins 3)
    (h : trialLocalizedGuardCoeff c β g θ θ' k l d e ≠ 0) :
    (∀ i, θ (k i) ≠ 0) ∧ ∀ i, θ (l i) ≠ 0 := by
  unfold trialLocalizedGuardCoeff at h
  constructor
  · intro i hi
    fin_cases i
    · change θ (k 0) = 0 at hi
      simp [hi] at h
    · change θ (k 1) = 0 at hi
      simp [trialLocalizedGram_zero_left g θ θ' hi] at h
    · change θ (k 2) = 0 at hi
      simp [trialLocalizedGram_zero_left g θ θ' hi] at h
  · intro i hi
    fin_cases i
    · change θ (l 0) = 0 at hi
      simp [hi] at h
    · change θ (l 1) = 0 at hi
      simp [trialLocalizedGram_zero_right g θ θ' _ hi] at h
    · change θ (l 2) = 0 at hi
      simp [trialLocalizedGram_zero_right g θ θ' _ hi] at h

/-- The uniform Gram cost is the finite volume of the output band
times the squared pointwise column bound and the number of components. -/
theorem trialLocalizedGram_norm_le {g θ θ' : Space3 → ℝ} {D : Set Space3}
    (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (k l : Space3) (d e : Component) :
    ‖trialLocalizedGram g θ θ' k l d e‖ ≤
      Fintype.card Component * (volume : Measure Space3).real D *
        (6 * trialFourierScale^2 * (∫ y, ‖g y‖))^2 := by
  let C := 6 * trialFourierScale^2 * (∫ y, ‖g y‖)
  let f (a : Component) (p : Space3) :=
    conj (trialLocalizedColumn g θ θ' a d p k) * trialLocalizedColumn g θ θ' a e p l
  have hf (a : Component) (p : Space3) : ‖f a p‖ ≤ C^2 := by
    simp only [f, norm_mul, Complex.norm_conj, pow_two]
    exact mul_le_mul (trialLocalizedColumn_norm_le g hθ hθ' d a p k)
      (trialLocalizedColumn_norm_le g hθ hθ' e a p l) (norm_nonneg _) (by
        dsimp [C]
        exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (integral_nonneg fun y : Space3 => show 0 ≤ ‖g y‖ from norm_nonneg _))
  have hfD (a : Component) : D.indicator (f a) = f a := by
    funext p
    by_cases hp : p ∈ D
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp]
      have hz : θ' p = 0 := by
        by_contra hn
        exact hp (hSupp hn)
      simp [f, trialLocalizedColumn_output_support g θ θ' a d hz]
  have : IsFiniteMeasure ((volume : Measure Space3).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩
  have hb (a : Component) : ‖∫ p, f a p‖ ≤ (volume : Measure Space3).real D * C^2 := by
    rw [← hfD a, integral_indicator hD.measurableSet]
    exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hf a))).trans_eq
      (by rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real]; ring)
  calc
    _ ≤ ∑ a : Component, ‖∫ p, f a p‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Component, (volume : Measure Space3).real D * C^2 :=
      Finset.sum_le_sum fun a _ => hb a
    _ = _ := by simp [C, mul_assoc]

theorem trialLocalizedGram_diagonal (g θ θ' : Space3 → ℝ) (k : Space3) (d : Component) :
    trialLocalizedGram g θ θ' k k d d =
      ((∑ a : Component, ∫ p, ‖trialLocalizedColumn g θ θ' a d p k‖^2 : ℝ) : ℂ) := by
  unfold trialLocalizedGram
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Sector-independent bound for the guard coefficient on the physical
annulus, including the six one-leg square-root weights. -/
theorem trialLocalizedGuardCoeff_norm_le (c : Constants) (β : ℝ)
    {g θ θ' : Space3 → ℝ} {D : Set Space3} (hD : IsCompact D)
    (hSupp : Function.support θ' ⊆ D) (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) {R : ℝ} (hR : 0 ≤ R)
    (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R) (k l : Shell 3) (d e : Spins 3) :
    ‖trialLocalizedGuardCoeff c β g θ θ' k l d e‖ ≤
      |β| * (Fintype.card Component * (volume : Measure Space3).real D *
        (6 * trialFourierScale^2 * (∫ y, ‖g y‖))^2)^2 * (c.hbar * R)^3 := by
  let C := Fintype.card Component * (volume : Measure Space3).real D *
        (6 * trialFourierScale^2 * (∫ y, ‖g y‖))^2
  have hCR : 0 ≤ c.hbar * R := mul_nonneg c.quantum.le hR
  by_cases nz : trialLocalizedGuardCoeff c β g θ θ' k l d e = 0
  · rw [nz, norm_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (pow_nonneg hCR _)
  have hs := trialLocalizedGuardCoeff_support c β g θ θ' k l d e nz
  have hw (x : Space3) (hx : θ x ≠ 0) :
      Real.sqrt (c.hbar * ‖x‖) ≤ Real.sqrt (c.hbar * R) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hIn x hx) c.quantum.le)
  have h₀ : |if d 0 = e 0 then θ (k 0) * θ (l 0) else 0| ≤ 1 := by
    by_cases h : d 0 = e 0
    · rw [ite_eq_left h, abs_of_nonneg (mul_nonneg (hθ _).1 (hθ _).1)]
      exact (mul_le_mul (hθ _).2 (hθ _).2 (hθ _).1 zero_le_one).trans_eq (one_mul 1)
    · rw [ite_eq_right h, abs_zero]
      exact zero_le_one
  have h₁ := trialLocalizedGram_norm_le (g := g) hD hSupp hθ hθ' (k 1) (l 1) (d 1) (e 1)
  have h₂ := trialLocalizedGram_norm_le (g := g) hD hSupp hθ hθ' (k 2) (l 2) (d 2) (e 2)
  change ‖trialLocalizedGram g θ θ' (k 1) (l 1) (d 1) (e 1)‖ ≤ C at h₁
  change ‖trialLocalizedGram g θ θ' (k 2) (l 2) (d 2) (e 2)‖ ≤ C at h₂
  have hP :
      |∏ i : Fin 3, Real.sqrt (c.hbar * ‖k i‖) * Real.sqrt (c.hbar * ‖l i‖)| ≤
        (c.hbar * R)^3 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ ≤ ∏ _ : Fin 3, c.hbar * R := Finset.prod_le_prod₀
        (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) fun i _ => by
          rw [← Real.mul_self_sqrt hCR]
          exact mul_le_mul (hw (k i) (hs.1 i)) (hw (l i) (hs.2 i))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by simp
  change ‖trialLocalizedGuardCoeff c β g θ θ' k l d e‖ ≤ |β| * C^2 * (c.hbar * R)^3
  rw [trialLocalizedGuardCoeff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |β| * 1 * C * C * (c.hbar * R)^3 :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
        h₁ (norm_nonneg _) (by positivity)) h₂ (norm_nonneg _)
        (mul_nonneg (by positivity) ((norm_nonneg _).trans h₁)))
        hP (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity)
          ((norm_nonneg _).trans h₁)) ((norm_nonneg _).trans h₁))
    _ = _ := by ring

end QG.Scalar.Scattering
