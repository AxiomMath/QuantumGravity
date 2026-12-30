import QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity

/-! Uniform strong and physical weak estimates for the removal Gram density. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private realMultiplier realMultiplier_symmetric realMultiplier_norm_le
  from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private gramWeight from QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs symmetric_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1200000

private abbrev GramPhase := ↥freeSpace

/-- The quartic value, cubic gradient and physical weak Hessian have
one uniform bound for every bounded measurable real weight. -/
theorem newtonGramDensity_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
      {t : ℝ} (z : GramPhase), ‖z‖ ≤ t →
      |newtonGramDensity hw hwC z| ≤ C * M * t ^ 4 ∧
      ‖newtonGramDensityGradient hw hwC z‖ ≤ C * M * t ^ 3 ∧
      ∀ u v : GramPhase, |fderiv ℝ (fderiv ℝ (newtonGramDensity hw hwC)) z u v| ≤
        C * M * t ^ 2 * weakNorm u * weakNorm v := by
  let K := ‖weakHilbert‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let C := K ^ 4 + 12 * K ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro w M hw hwC t z hzt
  let A := realMultiplier hw hwC
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have ht : 0 ≤ t := (norm_nonneg _).trans hzt
  have hA : ‖A‖ ≤ M := realMultiplier_norm_le hw hwC
  have hAstrong : ‖A z‖ ≤ M * t :=
    (A.le_opNorm z).trans (mul_le_mul hA hzt (norm_nonneg _) hM)
  have hAweak (u : GramPhase) : weakNorm (A u) ≤ M * weakNorm u :=
    symmetric_weakNorm A hM hA (realMultiplier_symmetric hw hwC) u
  have hwz : weakNorm z ≤ K * t := (weakHilbert.le_opNorm z).trans
    (mul_le_mul (by dsimp [K]; linarith) hzt (norm_nonneg _) hK.le)
  have he₀ : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; positivity
  have he : strongFree z ≤ K ^ 2 * t ^ 2 := by
    rw [strongFree_weakNorm, ← mul_pow]
    exact pow_le_pow_left₀ (weakNorm_nonneg _) hwz _
  have hAc : weakNorm (A z) ≤ M * (K * t) :=
    (hAweak z).trans (mul_le_mul_of_nonneg_left hwz hM)
  have hPair (u v : GramPhase) {a : ℝ} (ha : weakNorm u ≤ a) :
      |trialWeakPhasePair u v| ≤ 2 * (a * weakNorm v) :=
    (weakPair_abs u v).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha (weakNorm_nonneg _)) (by norm_num))
  have hp (u : GramPhase) : |trialWeakPhasePair z u| ≤ 2 * (K * t * weakNorm u) :=
    hPair z u hwz
  have hpA (u : GramPhase) :
      |trialWeakPhasePair (A z) u| ≤ 2 * (M * (K * t) * weakNorm u) :=
    hPair (A z) u hAc
  have hWeight : |gramWeight hw hwC z| ≤ M * (K ^ 2 * t ^ 2) := by
    rw [gramWeight, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    change (2 : ℝ)⁻¹ * |trialWeakPhasePair (A z) z| ≤ _
    calc
      _ ≤ (2 : ℝ)⁻¹ * (2 * (M * (K * t) * (K * t))) := by
        exact mul_le_mul_of_nonneg_left ((hpA z).trans (by gcongr)) (by norm_num)
      _ = _ := by ring
  have hValC : K ^ 4 ≤ C := le_add_of_nonneg_right (by positivity)
  have hGradC : 2 * K ^ 2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg K, pow_nonneg hK.le 4]
  have hHessC : 12 * K ^ 2 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [newtonGramDensity, abs_mul, abs_of_nonneg he₀]
    calc
      _ ≤ (K ^ 2 * t ^ 2) * (M * (K ^ 2 * t ^ 2)) := by gcongr
      _ = K ^ 4 * M * t ^ 4 := by ring
      _ ≤ _ := by gcongr
  · calc
      ‖newtonGramDensityGradient hw hwC z‖ ≤
          strongFree z * ‖A z‖ + |gramWeight hw hwC z| * ‖z‖ := by
        unfold newtonGramDensityGradient
        simpa only [A, norm_smul, Real.norm_eq_abs, abs_of_nonneg he₀] using
          norm_add_le (strongFree z • A z) (gramWeight hw hwC z • z)
      _ ≤ (K ^ 2 * t ^ 2) * (M * t) + (M * (K ^ 2 * t ^ 2)) * t := by gcongr
      _ = (2 * K ^ 2) * M * t ^ 3 := by ring
      _ ≤ _ := by gcongr
  · intro u v
    rw [newtonGramDensity_hessian]
    have hAuv : |trialWeakPhasePair (A u) v| ≤ 2 * (M * weakNorm u * weakNorm v) :=
      hPair (A u) v (hAweak u)
    calc
      _ ≤ strongFree z * |trialWeakPhasePair (A u) v| +
          |trialWeakPhasePair z u| * |trialWeakPhasePair (A z) v| +
          |trialWeakPhasePair (A z) u| * |trialWeakPhasePair z v| +
          |gramWeight hw hwC z| * |trialWeakPhasePair u v| := by
        have habs (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
          linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
        simpa only [abs_mul, abs_of_nonneg he₀] using habs
          (strongFree z * trialWeakPhasePair (A u) v)
          (trialWeakPhasePair z u * trialWeakPhasePair (A z) v)
          (trialWeakPhasePair (A z) u * trialWeakPhasePair z v)
          (gramWeight hw hwC z * trialWeakPhasePair u v)
      _ ≤ (K ^ 2 * t ^ 2) * (2 * (M * weakNorm u * weakNorm v)) +
          (2 * (K * t * weakNorm u)) * (2 * (M * (K * t) * weakNorm v)) +
          (2 * (M * (K * t) * weakNorm u)) * (2 * (K * t * weakNorm v)) +
          (M * (K ^ 2 * t ^ 2)) * (2 * (weakNorm u * weakNorm v)) := by
        have habs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
            a * b ≤ c * d := mul_le_mul hac hbd hb (ha.trans hac)
        exact add_le_add
          (add_le_add (add_le_add (habs he₀ (abs_nonneg _) he hAuv)
            (habs (abs_nonneg _) (abs_nonneg _) (hp u) (hpA v)))
            (habs (abs_nonneg _) (abs_nonneg _) (hpA u) (hp v)))
          (habs (abs_nonneg _) (abs_nonneg _) hWeight (weakPair_abs u v))
      _ = (12 * K ^ 2) * M * t ^ 2 * weakNorm u * weakNorm v := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHessC hM) (sq_nonneg _))
          (weakNorm_nonneg _)) (weakNorm_nonneg _)

end QG.Scalar.Laboratory
