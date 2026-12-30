import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! Annular approximation of a Newton exit centre with two frequency moments. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Fields (responseCoherentSquareCenter responseSquareLinearLabel)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_indicator smul_amp_indicator amp_indicator_norm_le
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private response_normAmp_add response_weight_le_of_weight
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
open private square_weight_smul from QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation
open private integral_sq_eq sq_integrable sq_nonnegative from QG.Scalar.Fields.Probes.Moments.ResponseCoherentSquare

private def exitLabelCut (n : ℕ) : Set Space3 :=
  {k | 0 < ‖k‖ ∧ ‖k‖ ≤ (n : ℝ) ∧ ‖k‖ ^ (-3 / 4 : ℝ) ≤ (n : ℝ)}

private theorem exitLabelCut_measurable (n : ℕ) : MeasurableSet (exitLabelCut n) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    ((measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le (show Measurable (fun k : Space3 => ‖k‖ ^ (-3 / 4 : ℝ)) by fun_prop)
        measurable_const))

private theorem exitLabelCut_tendsto {f : Amp} (hf : Amplitude f) :
    Tendsto (fun n => ampLp ((exitLabelCut n).indicator f)) atTop (𝓝 (ampLp f)) := by
  let err (n : ℕ) := (exitLabelCut n).indicator f - f
  have hErr (n : ℕ) : Amplitude (err n) :=
    amplitude_sub (amplitude_indicator hf (exitLabelCut_measurable n)) hf
  have hBound : ∀ᶠ n : ℕ in atTop, ∀ᵐ k : Space3 ∂volume,
      ‖ScalarModel.sq (err n) k‖ ≤ ScalarModel.sq f k := by
    refine Eventually.of_forall fun n => ae_of_all _ fun k => ?_
    rw [Real.norm_of_nonneg (sq_nonnegative _ _)]
    by_cases hk : k ∈ exitLabelCut n
    · simpa [err, hk, ScalarModel.sq] using sq_nonnegative f k
    · simp [err, hk, ScalarModel.sq]
  have hPointwise : ∀ᵐ k : Space3 ∂volume,
      Tendsto (fun n => ScalarModel.sq (err n) k) atTop (𝓝 0) := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖k‖ (‖k‖ ^ (-3 / 4 : ℝ)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hCut : k ∈ exitLabelCut n :=
      ⟨norm_pos_iff.mpr hk, (le_max_left _ _).trans (hN.trans hn'),
        (le_max_right _ _).trans (hN.trans hn')⟩
    simp [err, hCut, ScalarModel.sq]
  have hInt : Tendsto (fun n => ∫ k, ScalarModel.sq (err n) k) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun n => ScalarModel.sq (err n)) (f := fun _ => 0) (ScalarModel.sq f)
      (Eventually.of_forall fun n => (sq_integrable (hErr n)).aestronglyMeasurable)
      hBound (sq_integrable hf) hPointwise
  have hNorm : Tendsto (fun n => normAmp (err n)) atTop (𝓝 0) := by
    have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hInt
    have hSq (n : ℕ) : Real.sqrt (normAmp (err n)^2) = normAmp (err n) :=
      Real.sqrt_sq (Real.sqrt_nonneg _)
    simpa only [Function.comp_def, integral_sq_eq (hErr _), hSq, Real.sqrt_zero] using hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine hNorm.congr' (Eventually.of_forall fun n => ?_)
  change normAmp (err n) = ‖ampLp ((exitLabelCut n).indicator f) - ampLp f‖
  rw [← ampLp_sub (amplitude_indicator hf (exitLabelCut_measurable n)) hf, ampLp_norm (hErr n)]

private theorem exitLabelCut_weight_three {f : Amp} (hf : Amplitude f) (n : ℕ) :
    Amplitude (weightAmp (labelWeight 3) ((exitLabelCut n).indicator f)) := by
  let p := (exitLabelCut n).indicator (labelWeight 3)
  let C := (1 + (n : ℝ))^3 * (1 + (n : ℝ))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hp : Measurable p :=
    (LabelBounds.measurable_labelWeight 3).indicator (exitLabelCut_measurable n)
  have hDom (k : Space3) : |p k| ≤ |C| := by
    rw [abs_of_nonneg hC]
    change |(exitLabelCut n).indicator (labelWeight 3) k| ≤ C
    by_cases hk : k ∈ exitLabelCut n
    · have hUpper : ‖k‖ ≤ (n : ℝ) := hk.2.1
      have hLower : ‖k‖ ^ (-3 / 4 : ℝ) ≤ (n : ℝ) := hk.2.2
      rw [indicator_of_mem hk, labelWeight, abs_of_nonneg (by positivity)]
      exact mul_le_mul
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hUpper 1) 3)
        (add_le_add_right hLower 1) (by positivity) (by positivity)
    · rwa [indicator_of_notMem hk, abs_zero]
  have hw : Amplitude (weightAmp (fun _ => C) f) := amplitude_smul _ hf
  have hEq : weightAmp (labelWeight 3) ((exitLabelCut n).indicator f) = weightAmp p f := by
    funext k
    by_cases hk : k ∈ exitLabelCut n <;> simp [weightAmp, p, hk]
  rw [hEq]
  exact (response_weight_le_of_weight hf hp hw hDom).1

private theorem square_center_eq_frequency_norm {f : Amp}
    (hf : Amplitude (weightAmp (fun k => ‖k‖) f)) :
    responseCoherentSquareCenter f = normAmp (weightAmp (fun k => ‖k‖) f)^2 := by
  rw [responseCoherentSquareCenter, ← integral_sq_eq hf]
  congr 1
  funext k
  simp only [ScalarModel.sq, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg k), mul_pow, Finset.mul_sum]

private theorem exit_linear_weight_le (k : Space3) :
    labelWeight 0 k * ‖k‖^2 ≤ 2 * (‖k‖ + ‖k‖^2) := by
  by_cases hk : k = 0
  · simp [hk]
  let r := ‖k‖
  have hr : 0 < r := norm_pos_iff.mpr hk
  have hprod : r ^ (-3 / 4 : ℝ) * r^2 = r ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    norm_num
  have hpow : r ^ (5 / 4 : ℝ) ≤ r + r^2 := by
    by_cases h : r ≤ 1
    · have hle := Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num : (1 : ℝ) ≤ 5 / 4)
      rw [Real.rpow_one] at hle
      exact hle.trans (le_add_of_nonneg_right (sq_nonneg _))
    · have hle := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (by norm_num : (5 / 4 : ℝ) ≤ (2 : ℕ))
      rw [Real.rpow_natCast] at hle
      exact hle.trans (le_add_of_nonneg_left hr.le)
  change (1 + r)^0 * (1 + r ^ (-3 / 4 : ℝ)) * r^2 ≤ 2 * (r + r^2)
  rw [pow_zero, one_mul, add_mul, one_mul, hprod]
  linarith only [hpow, hr]

private theorem exit_linear_label_bound {f : Amp} (hf : Amplitude f)
    (h₁ : Amplitude (weightAmp (fun k => ‖k‖) f))
    (h₂ : Amplitude (weightAmp (fun k => ‖k‖^2) f)) :
    Amplitude (weightAmp (labelWeight 0) (responseSquareLinearLabel f)) ∧
      normAmp (weightAmp (labelWeight 0) (responseSquareLinearLabel f)) ≤
        2 * (normAmp (weightAmp (fun k => ‖k‖) f) + normAmp (weightAmp (fun k => ‖k‖^2) f)) := by
  let p (k : Space3) := labelWeight 0 k * ‖k‖^2
  let q (k : Space3) := 2 * (‖k‖ + ‖k‖^2)
  have hp : Measurable p := (LabelBounds.measurable_labelWeight 0).mul (measurable_norm.pow_const 2)
  have hqEq : weightAmp q f =
      (2 : ℂ) • (weightAmp (fun k => ‖k‖) f + weightAmp (fun k => ‖k‖^2) f) := by
    funext k i
    simp only [q, weightAmp, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_ofNat]
    ring
  have hq : Amplitude (weightAmp q f) := hqEq ▸ amplitude_smul _ (amplitude_add h₁ h₂)
  have hDom (k : Space3) : |p k| ≤ |q k| := by
    rw [abs_of_nonneg (by dsimp [p, labelWeight]; positivity),
      abs_of_nonneg (by dsimp [q]; positivity)]
    exact exit_linear_weight_le k
  obtain ⟨hP, hPn⟩ := response_weight_le_of_weight hf hp hq hDom
  have hEq : weightAmp (labelWeight 0) (responseSquareLinearLabel f) = Complex.I • weightAmp p f := by
    rw [responseSquareLinearLabel, square_weight_smul]
    congr 1
    funext k i
    simp only [p, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hEq]
  refine ⟨amplitude_smul _ hP, ?_⟩
  rw [← ampLp_norm (amplitude_smul _ hP), ampLp_smul _ hP, norm_smul, Complex.norm_I, one_mul,
    ampLp_norm hP]
  refine hPn.trans ?_
  rw [hqEq, ← ampLp_norm (amplitude_smul _ (amplitude_add h₁ h₂)),
    ampLp_smul _ (amplitude_add h₁ h₂),
    norm_smul, Complex.norm_ofNat, ampLp_norm (amplitude_add h₁ h₂)]
  exact mul_le_mul_of_nonneg_left (response_normAmp_add h₁ h₂) zero_le_two

/-- Infrared and ultraviolet cuts give strongly convergent ordinary
amplitudes with the square centre bounded by its original value and a
uniform linear price. -/
theorem newton_exit_approximation {f : Amp} (hf : Amplitude f)
    (h₁ : Amplitude (weightAmp (fun k => ‖k‖) f))
    (h₂ : Amplitude (weightAmp (fun k => ‖k‖^2) f)) :
    ∃ g : ℕ → Amp, Tendsto (fun n => ampLp (g n)) atTop (𝓝 (ampLp f)) ∧
      ∀ n, Amplitude (g n) ∧ Amplitude (weightAmp (fun k => ‖k‖^2) (g n)) ∧
        Amplitude (weightAmp (labelWeight 3) (g n)) ∧
        responseCoherentSquareCenter (g n) ≤ responseCoherentSquareCenter f ∧
        Amplitude (weightAmp (labelWeight 0) (responseSquareLinearLabel (g n))) ∧
        normAmp (weightAmp (labelWeight 0) (responseSquareLinearLabel (g n))) ≤
          2 * (normAmp (weightAmp (fun k => ‖k‖) f) + normAmp (weightAmp (fun k => ‖k‖^2) f)) := by
  let g (n : ℕ) := (exitLabelCut n).indicator f
  obtain ⟨hLinear, hPrice⟩ := exit_linear_label_bound hf h₁ h₂
  refine ⟨g, exitLabelCut_tendsto hf, ?_⟩
  intro n
  have hm := exitLabelCut_measurable n
  have hg₁ : Amplitude (weightAmp (fun k => ‖k‖) (g n)) := by
    simpa only [g, weightAmp_indicator] using amplitude_indicator h₁ hm
  have hg₂ : Amplitude (weightAmp (fun k => ‖k‖^2) (g n)) := by
    simpa only [g, weightAmp_indicator] using amplitude_indicator h₂ hm
  refine ⟨amplitude_indicator hf hm, hg₂, exitLabelCut_weight_three hf n, ?_, ?_⟩
  · rw [square_center_eq_frequency_norm hg₁, square_center_eq_frequency_norm h₁]
    have hNorm : normAmp (weightAmp (fun k => ‖k‖) (g n)) ≤ normAmp (weightAmp (fun k => ‖k‖) f) := by
      simpa only [g, weightAmp_indicator] using amp_indicator_norm_le h₁ hm
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2
  · simp only [g, responseSquareLinearLabel, weightAmp_indicator, smul_amp_indicator]
    exact ⟨amplitude_indicator hLinear hm, (amp_indicator_norm_le hLinear hm).trans hPrice⟩

end QG.Scalar.Laboratory
