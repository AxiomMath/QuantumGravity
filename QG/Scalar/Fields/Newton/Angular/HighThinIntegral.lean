import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterTest
import QG.Scalar.Laboratory.Newton.Densities.NewtonLocalizedVolume
import QG.Scalar.Fields.Newton.Angular.NewtonBumpLimit
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! The thin wave estimate pairs with the local density in spatial L². -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private centerPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private centerPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterHessian
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private norm_sq_L2 from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private center_intensity_integral from QG.Scalar.Laboratory.Newton.Densities.NewtonCenterTest
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_compactSupport positionBump_abs_le_one
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- A bounded thin-direction wave pairs with the localized density by
Cauchy–Schwarz. The other term uses the total incident intensity. -/
theorem high_thin_integral {θ θ' : Space3 → ℝ} {ℓ R : ℝ}
    (Z : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R)
    (hℓ : 1 ≤ ℓ) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x z : E) {M P : ℝ}, weakNorm x ≤ 1 → 0 ≤ M → 0 ≤ P →
      (∀ b, ‖Z.wave b z‖ ≤ P) → ∀ (f a : Space3 → ℝ), Measurable f →
      (∀ b, |f b| ≤ M * weakNorm (Z.localize b x)) → (∀ b, |a b| ≤ M * P) →
      |∫ b, ‖Z.wave b x‖ ^ 2 * a b + f b * centerPair (Z.wave b) x z| ≤ C * M * P := by
  obtain ⟨V, hV, hVolume⟩ := newton_localized_volume
  obtain ⟨_, _, hBump⟩ := newton_bump_bound
  let D := V * (ℓ * Real.sqrt ℓ)
  have hℓ₀ : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨1 + 2 * D, by positivity, ?_⟩
  intro x z M P hx hM hP hWave f a hf hLocal ha
  let W (b : Space3) := ‖Z.wave b x‖
  have hI : Integrable (fun b => W b ^ 2) ∧ (∫ b, W b ^ 2) ≤ 1 :=
    center_intensity_integral Z hθ (taper_abs hθ₁) hθR x hx
  have hW : MemLp W 2 volume := by
    have hAe := trialEinsteinTaperedPosition_ae Z hθ (taper_abs hθ₁) hθR x
    exact (Lp.memLp (trialEinsteinTaperedPosition hθ (taper_abs hθ₁) (weakHilbert x))).norm.ae_eq
      (hAe.mono fun _ h => congrArg norm h)
  have hG : Measurable (fun b : Space3 => trialPositionBump (ℓ⁻¹ • b)) :=
    (trialPositionBump_contDiff 0).continuous.measurable.comp (by fun_prop)
  have hGi : Integrable (fun b : Space3 => trialPositionBump (ℓ⁻¹ • b)) :=
    ((trialPositionBump_contDiff 0).continuous.integrable_of_hasCompactSupport
      positionBump_compactSupport).comp_smul (inv_ne_zero hℓ₀.ne')
  obtain ⟨hf₂, hfBound⟩ := hVolume hℓ hM hθ (taper_abs hθ₁) hθ' (taper_abs hθ'₁)
    x (fun b => Z.localize b x)
    (fun b => trialEinsteinInstalledLocalizer_eq Z hG (fun _ => positionBump_abs_le_one _)
      hGi hθ hθ₁ hθR hθ' hθ'₁ b (hBump ℓ hℓ b) x) f hf hLocal
  have hSq : (∫ b, |f b| ^ 2) = ‖hf₂.toLp f‖ ^ 2 := by
    rw [norm_sq_L2]
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with b hb
    rw [hb, Real.norm_eq_abs]
  have hPairPrice : (∫ b, |f b| * W b) ≤ D * M := by
    have hCS := integral_mul_le_sqrt_integral_sq_mul hf₂.norm hW
      (fun b => norm_nonneg (f b)) (fun b => norm_nonneg (Z.wave b x))
    simp only [Real.norm_eq_abs] at hCS
    rw [hSq, Real.sqrt_sq (norm_nonneg _)] at hCS
    calc
      _ ≤ ‖hf₂.toLp f‖ * Real.sqrt (∫ b, W b ^ 2) := hCS
      _ ≤ ‖hf₂.toLp f‖ * 1 :=
        mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hI.2).trans_eq Real.sqrt_one) (norm_nonneg _)
      _ ≤ V * M * weakNorm x * (ℓ * Real.sqrt ℓ) := by simpa only [mul_one] using hfBound
      _ ≤ V * M * 1 * (ℓ * Real.sqrt ℓ) := by gcongr
      _ = D * M := by dsimp only [D]; ring
  have hProduct : Integrable (fun b => |f b| * W b) := by
    simpa only [Real.norm_eq_abs, Pi.mul_def] using hf₂.norm.integrable_mul hW
  let F (b : Space3) := W b ^ 2 * (M * P) + (|f b| * W b) * (2 * P)
  have hF : Integrable F := (hI.1.mul_const (M * P)).add (hProduct.mul_const (2 * P))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hF (Eventually.of_forall fun b => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (sq_nonneg ‖Z.wave b x‖)]
    have hPair : |centerPair (Z.wave b) x z| ≤ 2 * W b * P := by
      exact (centerPair_abs _ _ _).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWave b) (norm_nonneg _))
          (by norm_num : 0 ≤ (2 : ℝ))).trans_eq (by dsimp only [W]; ring))
    calc
      _ ≤ W b ^ 2 * (M * P) + |f b| * (2 * W b * P) :=
        add_le_add (mul_le_mul_of_nonneg_left (ha b) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hPair (abs_nonneg _))
      _ = F b := by dsimp only [F]; ring
  · dsimp only [F]
    rw [integral_add (hI.1.mul_const _) (hProduct.mul_const _), integral_mul_const, integral_mul_const]
    calc
      _ ≤ 1 * (M * P) + (D * M) * (2 * P) :=
        add_le_add (mul_le_mul_of_nonneg_right hI.2 (mul_nonneg hM hP))
          (mul_le_mul_of_nonneg_right hPairPrice (by positivity))
      _ = _ := by ring

end QG.Scalar.Fields
