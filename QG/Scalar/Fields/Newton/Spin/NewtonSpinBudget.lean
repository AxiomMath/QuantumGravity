import QG.Scalar.Fields.Newton.Spin.NewtonSpinProduct
import QG.Scalar.Fields.Operators.Frequency
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalAnnulus

/-! The physical annulus bounds spin-product norms by the amplitude energy. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

set_option autoImplicit false

/-- An unnormalized product of `k` spin amplitudes has the `k`-th power
of the one-leg amplitude norm. -/
theorem newtonSpinProduct_norm (k : ℕ) {f : Amp} (hf : Amplitude f) :
    ‖newtonSpinProduct k hf‖ = normAmp f ^ k := by
  have hNorm : 0 ≤ normAmp f := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg hNorm k)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), newtonSpinProduct_inner, pair_norm_sq hf,
    RCLike.re_eq_complex_re, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact pow_right_comm _ 2 k

/-- The physical annulus has a positive leg energy floor. An amplitude with
the stated energy budget then has uniformly bounded indicated spin products. -/
theorem newton_spin_budget (c : Constants) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ γ > (0 : ℝ), ∃ A ≥ (1 : ℝ),
      (∀ k ∈ trialPhysicalAnnulus c j 1, γ ≤ c.hbar * ‖k‖) ∧
      ∀ {f : Amp} (hf : Amplitude f), Amplitude (toEnergy c f) →
        normAmp (toEnergy c f)^2 ≤ 4*c.mass*a → ∀ k : ℕ,
        ‖newtonSpinProduct k (newton_indicator_amp (trialPhysicalAnnulus_measurable c j 1) hf)‖ ≤ A^k := by
  let V := trialPhysicalAnnulus c j 1
  let γ := c.mass * (Real.exp (-(j : ℝ)^4) / 2)
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hLower (q : Space3) (hq : q ∈ V) : γ ≤ c.hbar * ‖q‖ := by
    have hLeg := (trialPhysicalAnnulus_legEnergy c j zero_lt_one hq).1
    rw [div_one, legEnergy] at hLeg
    simpa only [γ, mul_comm c.mass] using (le_div_iff₀ hMass).mp hLeg
  let t := (Real.sqrt γ)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let B := Real.sqrt (4*c.mass*a)
  refine ⟨γ, hγ, max 1 (t*B), le_max_left _ _, hLower, ?_⟩
  intro f hf hEnergy hBudget k
  have hScaled := amplitude_smul (t : ℂ) hEnergy
  have hDom (q : Space3) (i : Component) :
      ‖(V.indicator f) q i‖ ≤ ‖(((t : ℂ) • toEnergy c f) : Amp) q i‖ := by
    by_cases hq : q ∈ V
    · rw [indicator_of_mem hq]
      change ‖f q i‖ ≤ ‖(t : ℂ) • ((Real.sqrt (c.hbar * ‖q‖)) • f q i)‖
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
      apply le_mul_of_one_le_left (norm_nonneg _)
      exact (inv_mul_cancel₀ (Real.sqrt_pos_of_pos hγ).ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hLower q hq)) ht)
    · rw [indicator_of_notMem hq, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have hScale : normAmp ((t : ℂ) • toEnergy c f) = t * normAmp (toEnergy c f) := by
    rw [← ampLp_norm hScaled, ampLp_smul _ hEnergy, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht, ampLp_norm hEnergy]
  have hB : normAmp (toEnergy c f) ≤ B := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 4*c.mass*a)]
    exact hBudget
  rw [newtonSpinProduct_norm]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ k
  calc
    _ ≤ normAmp ((t : ℂ) • toEnergy c f) :=
      normAmp_le_of_component_le
        (newton_indicator_amp (trialPhysicalAnnulus_measurable c j 1) hf) hScaled hDom
    _ ≤ t * B := hScale.trans_le (mul_le_mul_of_nonneg_left hB ht)
    _ ≤ max 1 (t * B) := le_max_right _ _

end QG.Scalar.Fields
