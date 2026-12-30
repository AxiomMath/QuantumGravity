import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomial
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedPair
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Integration by parts on a negative time-frequency band. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Endpoint cancellation lets the derivative cost control the pairing with
one inverse power of the lower time frequency. -/
theorem stationWardTimePair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {l H B : ℝ} (hl : 0 < l) (hH : 1 ≤ H) (hB : 0 < B)
    (S : Finset ℤ) (hS : ∀ k ∈ S, k < 0 ∧ H ≤ 1+|(k:ℝ)|)
    (x : ℤ → E) (Z V : ℝ → E) (hV : ContinuousOn V (Icc 0 l))
    (hZ : ∀ t ∈ Icc 0 l, HasDerivAt Z (V t) t) (h₀ : Z 0 = 0) (h₁ : Z l = 0)
    (cost : (∫ t in (0:ℝ)..l, ‖V t‖^2) ≤ B^2 * ∑ k ∈ S, ‖x k‖^2) :
    |∫ t in (0:ℝ)..l, (⟪Z t, stationWavePolynomial l S x t⟫_ℂ).im| ≤
      (B*l/Real.pi)/H * ∑ k ∈ S, ‖x k‖^2 := by
  let C := l / (Real.pi * H)
  have hC : 0 < C := div_pos hl (mul_pos Real.pi_pos (lt_of_lt_of_le zero_lt_one hH))
  let c (k : ℤ) : ℂ := (l : ℂ) / (2 * Real.pi * Complex.I * k)
  let y (k : ℤ) := c k • x k
  let P := stationWavePolynomial l S x
  let A := stationWavePolynomial l S y
  have hAc (t : ℝ) : HasDerivAt A (P t) t := by
    have hTerm (k : ℤ) (hk : k ∈ S) :
        HasDerivAt (fun t : ℝ => fourier k (t : AddCircle l) • y k)
          (fourier k (t : AddCircle l) • x k) t := by
      let : Fact (0 < l) := ⟨hl⟩
      have hk' : -k ≠ 0 := neg_ne_zero.mpr (hS k hk).1.ne
      have hFourier :
          HasDerivAt (fun t : ℝ => c k * fourier k (t : AddCircle l))
            (fourier k (t : AddCircle l)) t := by
        simpa only [c, neg_neg, Int.cast_neg, mul_neg, neg_mul] using
          (has_antideriv_at_fourier_neg (T := l) ‹Fact (0 < l)› hk' t)
      simpa only [y, smul_smul, mul_comm (c k)] using hFourier.smul_const (x k)
    exact (HasDerivAt.fun_sum hTerm).const_smul ((Real.sqrt l)⁻¹)
  have hNorm (k : ℤ) (hk : k ∈ S) : ‖c k‖ ≤ C := by
    have hk' : (k : ℝ) ≤ -1 := by
      have hkneg := (hS k hk).1
      exact_mod_cast (show k ≤ -1 by omega)
    have hK : H ≤ 2 * |(k:ℝ)| := by
      have hAbs : 1 ≤ |(k:ℝ)| := by rw [abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)]; linarith
      linarith [(hS k hk).2]
    have hD : 0 < Real.pi * H := mul_pos Real.pi_pos (lt_of_lt_of_le zero_lt_one hH)
    have hLe := mul_le_mul_of_nonneg_left hK Real.pi_pos.le
    dsimp only [c]
    simp only [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hl, Complex.norm_intCast, abs_of_pos Real.pi_pos,
      Complex.norm_two]
    exact div_le_div_of_nonneg_left hl.le hD (by linarith)
  have hEnergyA : (∫ t in (0:ℝ)..l, ‖A t‖^2) ≤ C^2 * ∑ k ∈ S, ‖x k‖^2 := by
    have hParseval := stationWavePolynomial_norm (a := 0) hl S y
    rw [sub_zero] at hParseval
    change (∫ t in (0:ℝ)..l, ‖stationWavePolynomial l S y t‖^2) ≤ _
    rw [hParseval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    dsimp only [y]
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hNorm k hk) 2) (sq_nonneg _)
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hAc t).continuousAt
  have hP : Continuous P := by
    unfold P stationWavePolynomial
    exact continuous_const.smul (continuous_finsetSum S fun k _ =>
      ((map_continuous (fourier k)).comp (AddCircle.continuous_mk' _)).smul continuous_const)
  have hZc : ContinuousOn Z (Icc 0 l) := fun t ht => (hZ t ht).continuousAt.continuousWithinAt
  let p (t : ℝ) := (⟪Z t, P t⟫_ℂ).im
  let q (t : ℝ) := (⟪V t, A t⟫_ℂ).im
  have hp : ContinuousOn p (Icc 0 l) :=
    Complex.continuous_im.comp_continuousOn (hZc.inner hP.continuousOn)
  have hq : ContinuousOn q (Icc 0 l) :=
    Complex.continuous_im.comp_continuousOn (hV.inner hA.continuousOn)
  have hParts : (∫ t in (0:ℝ)..l, p t) = -(∫ t in (0:ℝ)..l, q t) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (⟪Z t, A t⟫_ℂ).im) (f' := fun t => p t + q t)
      (fun t ht => by
        rw [uIcc_of_le hl.le] at ht
        have hd := (hZ t ht).inner ℂ (hAc t)
        simpa only [p, q, Function.comp_def, Complex.imCLM_apply, Complex.add_im] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd)
      ((hp.add hq).intervalIntegrable_of_Icc hl.le)
    rw [h₀, h₁, inner_zero_left, inner_zero_left, Complex.zero_im, sub_self,
      intervalIntegral.integral_add (hp.intervalIntegrable_of_Icc hl.le)
        (hq.intervalIntegrable_of_Icc hl.le)] at hFTC
    linarith
  have hScaled : 0 < 2 * B * C := by positivity
  have hPoint (t : ℝ) : 2 * B * C * |q t| ≤ C^2 * ‖V t‖^2 + B^2 * ‖A t‖^2 := by
    have hInner : |q t| ≤ ‖V t‖ * ‖A t‖ :=
      (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
    have hBound := mul_le_mul_of_nonneg_left hInner hScaled.le
    nlinarith only [hBound, sq_nonneg (C * ‖V t‖ - B * ‖A t‖)]
  have hVi : IntervalIntegrable (fun t => ‖V t‖^2) volume 0 l :=
    (hV.norm.pow 2).intervalIntegrable_of_Icc hl.le
  have hAi := (hA.norm.pow 2).intervalIntegrable (μ := volume) 0 l
  have hInt := intervalIntegral.integral_mono_on hl.le
    ((hq.abs.intervalIntegrable_of_Icc hl.le).const_mul (2 * B * C))
    ((hVi.const_mul (C^2)).add (hAi.const_mul (B^2))) (fun t _ => hPoint t)
  rw [intervalIntegral.integral_add (hVi.const_mul (C^2)) (hAi.const_mul (B^2))] at hInt
  simp only [intervalIntegral.integral_const_mul] at hInt
  change |∫ t in (0:ℝ)..l, p t| ≤ _
  rw [hParts, abs_neg, show (B*l/Real.pi)/H = B * C by unfold C; ring]
  apply (mul_le_mul_iff_right₀ hScaled).mp
  calc
    _ ≤ 2 * B * C * (∫ t in (0:ℝ)..l, |q t|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hl.le) hScaled.le
    _ ≤ C^2 * (∫ t in (0:ℝ)..l, ‖V t‖^2) + B^2 * (∫ t in (0:ℝ)..l, ‖A t‖^2) := hInt
    _ ≤ _ := by
      have hv := mul_le_mul_of_nonneg_left cost (sq_nonneg C)
      have ha := mul_le_mul_of_nonneg_left hEnergyA (sq_nonneg B)
      nlinarith only [hv, ha]

end QG.Scalar.Measurements.Stations
