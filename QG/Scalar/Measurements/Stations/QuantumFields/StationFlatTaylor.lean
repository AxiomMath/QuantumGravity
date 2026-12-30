import QG.Scalar.Measurements.Area.Traces.RadialGram
import QG.Scalar.Measurements.Area.Exterior.Remainder
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A uniform Fourier estimate for the moment-free part of a radial profile. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Laboratory (transform1_of_integrable)
open QG.Scalar.Measurements.Area.Cone (GramData)
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open private expTerm from QG.Scalar.Measurements.Area.Traces.ScalarPhase
open private exp_tail_factorial from QG.Scalar.Measurements.Area.Exterior.Remainder
open private wave_integrable from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram

set_option autoImplicit false

private theorem stationFlatTaylor_tailRate (N : ℕ) (hN : 0 < N) {d : ℝ}
    (hd : 0 ≤ d) (hSmall : d ≤ (N : ℝ)/16) :
    (d^N/(N.factorial : ℝ))*Real.exp d ≤ (16 : ℝ)^5/(N : ℝ)^5 := by
  let m := (N : ℝ)
  have hm : 0 < m := by
    change 0 < (N : ℝ)
    exact_mod_cast hN
  have hBase : Real.exp (25/16 : ℝ) ≤ 16 := calc
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    _ = Real.exp 1 ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    _ ≤ (3 : ℝ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2
    _ ≤ _ := by norm_num
  have hPower := pow_le_pow_left₀ (Real.exp_pos (25/16 : ℝ)).le hBase N
  rw [← Real.exp_nat_mul] at hPower
  have hExp : Real.exp (m + m/16) / (16 : ℝ)^N ≤ Real.exp (-(m/2)) := by
    apply (div_le_iff₀ (by positivity : 0 < (16 : ℝ)^N)).mpr
    calc
      _ = Real.exp (-(m/2)) * Real.exp ((N : ℝ)*(25/16)) := by
        rw [← Real.exp_add]
        congr 1
        change m + m/16 = -(m/2) + m*(25/16)
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPower (Real.exp_pos _).le
  have hFifth : (m/2)^5/120 ≤ Real.exp (m/2) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (m/2) (by positivity) 5
  have hPoly : Real.exp (-(m/2)) ≤ (16 : ℝ)^5/m^5 := by
    apply (le_div_iff₀ (pow_pos hm 5)).mpr
    have h' : m^5/3840 ≤ Real.exp (m/2) := by
      rw [show m^5/3840 = (m/2)^5/120 by ring]
      exact hFifth
    calc
      _ = m^5/Real.exp (m/2) := by
        rw [Real.exp_neg]
        ring
      _ ≤ 3840 := by
        apply (div_le_iff₀ (Real.exp_pos _)).mpr
        simpa only [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (3840 : ℝ))).mp h'
      _ ≤ _ := by norm_num
  calc
    _ ≤ ((m/16)^N/(N.factorial : ℝ))*Real.exp (m/16) := by gcongr
    _ = (m^N/(N.factorial : ℝ))*Real.exp (m/16)/(16 : ℝ)^N := by
      rw [div_pow]
      ring
    _ ≤ Real.exp m * Real.exp (m/16)/(16 : ℝ)^N := by
      gcongr
      exact Real.pow_div_factorial_le_exp m hm.le N
    _ = Real.exp (m + m/16)/(16 : ℝ)^N := by rw [Real.exp_add]
    _ ≤ _ := hExp.trans hPoly

private theorem stationFlatTaylor_momentIntegrable {f : ℝ → ℝ} (hf : Continuous f)
    {B : ℝ} (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > B, f r = 0) (n : ℕ) :
    Integrable (fun r => f r * r^n) := by
  have hSupport : HasCompactSupport (fun r => f r * r^n) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := B)) ?_
    intro r hr
    exact ⟨le_of_not_gt fun h => hr (by simp [h₀ r h.le]),
      le_of_not_gt fun h => hr (by simp [hB r h])⟩
  exact (hf.mul (continuous_id.pow n)).integrable_of_hasCompactSupport hSupport

/-- Vanishing full-line power moments give a uniform fifth-order bound on
the Fourier transform of a profile supported on the interval [0,B]. -/
theorem stationFlatTaylor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {N : ℕ} {f : ℝ → ℝ}, 0 < B → 0 < N → GramData f →
      (∀ r ≤ 0, f r = 0) → (∀ r > B, f r = 0) →
      (∀ n < N, (∫ r : ℝ, f r * r^n) = 0) → ∀ ξ : ℝ,
      ‖transform1 f ξ‖ ≤ C * (1+B*|ξ|)^5 / (N : ℝ)^5 * ∫ r : ℝ, ‖f r‖ := by
  let q := Real.sqrt (2*Real.pi)
  have hq : 0 < q := Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  let C : ℝ := (16 : ℝ)^5/q
  refine ⟨C, div_pos (by positivity) hq, ?_⟩
  intro B N f hB hN hf h₀ hTop hMom ξ
  let D := B*|ξ|
  have hD : 0 ≤ D := mul_nonneg hB.le (abs_nonneg _)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let A : ℝ := (16 : ℝ)^5*(1+D)^5/(N : ℝ)^5
  let z (r : ℝ) : ℂ := Complex.I * ((-ξ*r : ℝ) : ℂ)
  let F (r : ℝ) : ℂ := Complex.exp (z r) * (f r : ℂ)
  have hF : Integrable F := wave_integrable hf.integrable ξ
  have hBound : ‖∫ r, F r‖ ≤ A * ∫ r, ‖f r‖ := by
    by_cases hSmall : D ≤ (N : ℝ)/16
    · let P (r : ℝ) : ℂ := ∑ n ∈ Finset.range N, expTerm (z r) n
      have hMomentI := stationFlatTaylor_momentIntegrable hf.continuous h₀ hTop
      have hTerm (n : ℕ) (r : ℝ) : expTerm (z r) n * (f r : ℂ) =
          ((Complex.I * ((-ξ : ℝ) : ℂ))^n/(n.factorial : ℂ)) *
            ((f r * r^n : ℝ) : ℂ) := by
        unfold expTerm z
        push_cast
        rw [show Complex.I * (-(ξ : ℂ)*(r : ℂ)) = (Complex.I * -(ξ : ℂ))*(r : ℂ) by ring,
          mul_pow]
        ring
      have hTermI (n : ℕ) : Integrable (fun r => expTerm (z r) n * (f r : ℂ)) := by
        simp_rw [hTerm]
        exact (Complex.ofRealCLM.integrable_comp (hMomentI n)).const_mul _
      have hPI : Integrable (fun r => P r * (f r : ℂ)) := by
        simp_rw [P, Finset.sum_mul]
        exact integrable_finsetSum _ fun n _ => hTermI n
      have hP : (∫ r, P r * (f r : ℂ)) = 0 := by
        simp_rw [P, Finset.sum_mul]
        rw [integral_finsetSum _ (fun n _ => hTermI n)]
        apply Finset.sum_eq_zero
        intro n hn
        simp_rw [hTerm, integral_const_mul]
        have hCast := Complex.ofRealCLM.integral_comp_comm (hMomentI n)
        change (∫ r, Complex.ofReal (f r*r^n)) = Complex.ofReal (∫ r, f r*r^n) at hCast
        rw [hCast, hMom n (Finset.mem_range.mp hn), Complex.ofReal_zero, mul_zero]
      have hCancel : (∫ r, F r) = ∫ r, (Complex.exp (z r) - P r) * (f r : ℂ) := by
        simp_rw [sub_mul]
        rw [integral_sub hF hPI, hP, sub_zero]
      have hA : (16 : ℝ)^5 / (N : ℝ)^5 ≤ A := by
        have hD₁ : 1 ≤ (1+D)^5 := one_le_pow₀ (by linarith)
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hD₁) (by positivity)
      rw [hCancel, ← integral_const_mul]
      apply norm_integral_le_of_norm_le (hf.integrable.norm.const_mul A)
      refine ae_of_all _ fun r => ?_
      by_cases hr₀ : r ≤ 0
      · simp [h₀ r hr₀]
      by_cases hrB : B < r
      · simp [hTop r hrB]
      have hr : ‖z r‖ ≤ D := by
        simp only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_neg, abs_of_nonneg (le_of_not_ge hr₀)]
        exact (mul_le_mul_of_nonneg_left (le_of_not_gt hrB) (abs_nonneg ξ)).trans_eq (mul_comm _ _)
      have hTail : ‖Complex.exp (z r) - P r‖ ≤ A :=
        (exp_tail_factorial (z r) N).trans
          ((stationFlatTaylor_tailRate N hN (norm_nonneg _) (hr.trans hSmall)).trans hA)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hTail (norm_nonneg _)
    · have hLarge : 1 ≤ A := by
        apply (le_div_iff₀ (pow_pos hN' 5)).mpr
        rw [one_mul, ← mul_pow]
        exact pow_le_pow_left₀ hN'.le (by linarith [lt_of_not_ge hSmall]) 5
      have hTrivial : ‖∫ r, F r‖ ≤ ∫ r, ‖f r‖ := by
        apply norm_integral_le_of_norm_le hf.integrable.norm
        refine ae_of_all _ fun r => ?_
        have hWave : ‖Complex.exp (z r)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
        simp [F, hWave, Complex.norm_real]
      exact hTrivial.trans (le_mul_of_one_le_left (integral_nonneg fun _ => norm_nonneg _) hLarge)
  rw [transform1_of_integrable hf.integrable, norm_div, Complex.norm_real, Real.norm_of_nonneg hq.le]
  change ‖∫ r, F r‖ / q ≤ _
  exact (div_le_div_of_nonneg_right hBound hq.le).trans_eq (by dsimp [C,A,D]; ring)

end QG.Scalar.Measurements.Stations
