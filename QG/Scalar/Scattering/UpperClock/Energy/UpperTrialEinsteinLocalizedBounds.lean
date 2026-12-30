import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorStrong
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStage

/-! The localized mass bound from the literal Taylor list and Fourier contraction. -/

noncomputable section
open Filter MeasureTheory Metric

namespace QG.Scalar.Scattering
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

/-- The `Z_j` density at a screened Fourier-localized amplitude. -/
def trialEinsteinBiasedTaylorDensity (c : Constants) (R a : ℝ) (j N : ℕ) (z : Amp) : ℝ :=
  normAmp z ^ 2 *
    (trialTaylorCutoff (trialEinsteinRemainder c (trialEinsteinStrongShear c)
      (trialStrongCoordinates R)) N (coordinates 0 z) + trialOrderedStageBeta a j * normAmp z ^ 2)

/-- Equation `sp:I:qu:localized-symbol` with the exact cutoff degree `j^4`.
The argument `ρ` is the inverse-Fourier intensity `|u_x|²` and `z b` is
the screened Fourier output `K_b x`. -/
def trialEinsteinLocalizedMass (c : Constants) (R a : ℝ) (j : ℕ)
    (ρ : Space3 → ℝ) (z : Space3 → Amp) : ℝ :=
  ∫ b, ρ b * trialEinsteinBiasedTaylorDensity c R a j (j ^ 4) (z b)

/-- Uniformly in both tapers, the Fourier radius, the stage and the
localization size, a strong bound for `K_b x` and an integrated intensity
bound for `u_x` give the actual mass cap in the localized-bounds lemma.
The constants depend on the selected Einstein energy and the two supplied
contraction constants. -/
theorem trialEinsteinLocalizedMass_abs_le (c : Constants) {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (R : ℝ) {a : ℝ} (ha : 0 < a) (j : ℕ)
      (ρ : Space3 → ℝ) (z : Space3 → Amp), K * Real.sqrt a ≤ r →
      Integrable ρ → (∀ b, 0 ≤ ρ b) → (∫ b, ρ b) ≤ D * a →
      (∀ b, X 2 (z b) ∧ xNorm 2 (z b) ≤ K * Real.sqrt a ∧
        ∀ᵐ k ∂volume, k ∉ closedBall (0 : Space3) R → z b k = 0) →
      AEStronglyMeasurable (fun b => ρ b * trialEinsteinBiasedTaylorDensity c R a j (j ^ 4) (z b))
        volume → |trialEinsteinLocalizedMass c R a j ρ z| ≤ C * a ^ (7 / 2 : ℝ) := by
  obtain ⟨r, C, hr, hC, hValue⟩ := trialEinsteinTaylorCutoff_strongBound c
  let B := K ^ 2 * (C * K ^ 3 + K ^ 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨r, D * B + 1, hr, by positivity, ?_⟩
  intro R a ha j ρ z hsmall hρ hpos hTotal hz hMeas
  let X := Real.sqrt a
  have hX : 0 < X := Real.sqrt_pos.2 ha
  have hXX : X ^ 2 = a := Real.sq_sqrt ha.le
  have hβ : trialOrderedStageBeta a j ≤ X := by
    unfold trialOrderedStageBeta
    exact mul_le_of_le_one_right hX.le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) (by norm_num)))
  have hβ₀ : 0 ≤ trialOrderedStageBeta a j := by unfold trialOrderedStageBeta; positivity
  have hzBound (b : Space3) :
      |trialEinsteinBiasedTaylorDensity c R a j (j ^ 4) (z b)| ≤ B * X ^ 5 := by
    obtain ⟨hb, hStrong, hSupport⟩ := hz b
    let E := normAmp (z b) ^ 2
    let T := trialTaylorCutoff (trialEinsteinRemainder c (trialEinsteinStrongShear c)
      (trialStrongCoordinates R)) (j ^ 4) (coordinates 0 (z b))
    have hE : E ≤ K ^ 2 * X ^ 2 := by
      have h := ((amplitude_norm_of_X hb).2.trans hStrong)
      have h₀ : 0 ≤ normAmp (z b) := Real.sqrt_nonneg _
      rw [← mul_pow]
      exact pow_le_pow_left₀ h₀ h 2
    have hT : |T| ≤ C * (K ^ 3 * X ^ 3) := by
      apply (hValue R (j ^ 4) hb (hStrong.trans hsmall) hSupport).trans
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hStrong 3) hC.le
    have hβE : |trialOrderedStageBeta a j * E| ≤ K ^ 2 * X ^ 3 := by
      rw [abs_of_nonneg (mul_nonneg hβ₀ (sq_nonneg _))]
      calc
        _ ≤ X * (K ^ 2 * X ^ 2) := mul_le_mul hβ hE (sq_nonneg _) hX.le
        _ = _ := by ring
    change |E * (T + trialOrderedStageBeta a j * E)| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ E * (|T| + |trialOrderedStageBeta a j * E|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
      _ ≤ (K ^ 2 * X ^ 2) * (C * (K ^ 3 * X ^ 3) + K ^ 2 * X ^ 3) :=
        mul_le_mul hE (add_le_add hT hβE) (by positivity) (by positivity)
      _ = _ := by dsimp only [B]; ring
  have hpoint (b : Space3) :
      ‖ρ b * trialEinsteinBiasedTaylorDensity c R a j (j ^ 4) (z b)‖ ≤ ρ b * (B * X ^ 5) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos b)]
    exact mul_le_mul_of_nonneg_left (hzBound b) (hpos b)
  have hDom := hρ.mul_const (B * X ^ 5)
  have hInt := hDom.mono' hMeas (Eventually.of_forall hpoint)
  have hPow : a ^ (7 / 2 : ℝ) = X ^ 7 := by
    rw [show X = Real.sqrt a from rfl, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    congr 1
    norm_num
  change |∫ b, ρ b * trialEinsteinBiasedTaylorDensity c R a j (j ^ 4) (z b)| ≤ _
  rw [← Real.norm_eq_abs, hPow]
  calc
    _ ≤ ∫ b, ‖ρ b * trialEinsteinBiasedTaylorDensity c R a j (j ^ 4) (z b)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ b, ρ b * (B * X ^ 5) := integral_mono hInt.norm hDom hpoint
    _ = (∫ b, ρ b) * (B * X ^ 5) := integral_mul_const _ _
    _ ≤ (D * a) * (B * X ^ 5) := mul_le_mul_of_nonneg_right hTotal (by positivity)
    _ = (D * B) * X ^ 7 := by rw [← hXX]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end QG.Scalar.Scattering
