import QG.Scalar.Fields.Newton.Angular.HighAngularWindow
import QG.Scalar.Fields.Newton.Angular.HighConeIntegral

/-! Fourth power of the incoming angular gain in the biased centre mass.
Keep the two wave slots in L², so the bound is uniform on the translated
centres and in the Taylor order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private remainderCut strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private remainder_bounds from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

private theorem angular_density (c : Constants) (β : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {d : ℝ}, d ≤ r → ∀ (N : ℕ) (z : ↥freeSpace),
      weakNorm z ≤ d → ‖z‖ ≤ d → |trialEinsteinDensity c N β z| ≤ C*d^4 := by
  obtain ⟨r,B,hr,hB,h⟩ := remainder_bounds c
  refine ⟨min r 1, B+|β|,lt_min hr zero_lt_one,by positivity,?_⟩
  intro d hd N z hw hz
  have hd₀ := (norm_nonneg _).trans hz
  have hE : strongFree z ≤ d^2 := by
    rw [strongFree_weakNorm]
    exact pow_le_pow_left₀ (weakNorm_nonneg _) hw 2
  have he : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; positivity
  have hR : |remainderCut c N z| ≤ B*d^2 := by
    refine (h N z (hz.trans (le_min_iff.mp hd).1)).1.trans ?_
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hz 3).trans ?_) hB.le
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (le_min_iff.mp hd).2
  rw [trialEinsteinDensity, abs_mul, abs_of_nonneg he]
  calc
    _ ≤ d^2 * (B*d^2 + |β| * d ^ 2) := by
      refine mul_le_mul hE ((abs_add_le _ _).trans (add_le_add hR ?_)) (abs_nonneg _) (sq_nonneg _)
      rw [abs_mul, abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left hE (abs_nonneg _)
    _ = _ := by ring

/-- This estimate applies on the full twelvefold ball of normalized
directions once the angular multiplier has been fixed. -/
theorem high_angular_mass (c : Constants) (β : ℝ) {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (Z : TrialEinsteinCenterOperators η θ θ' A R)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    ∃ C > (0:ℝ), ∀ᶠ u : ℝ in 𝓝 0, ∀ {y : Amp} (hy : X 2 y), normAmp y ≤ B →
      (∀ d, Integrable (fun k => ‖weightAmp θ y k d‖) ∧
        (∫ k, ‖weightAmp θ y k d‖) ≤ D*u^4) →
      ∀ N, |trialEinsteinCenterMass Z c N β (trialStrongPoint hy)| ≤ C*u^16 := by
  obtain ⟨r,H,hr,hH,hDensity⟩ := angular_density c β
  obtain ⟨K,hK,hWindow⟩ := high_angular_window Z hθ'
  refine ⟨H*(K*D)^4*B^2,by positivity,?_⟩
  have hId : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) := tendsto_id
  have hSmall : ∀ᶠ u : ℝ in 𝓝 0, K * (D*u^4) ≤ r :=
    (show Tendsto (fun u : ℝ => K * (D*u^4)) (𝓝 0) (𝓝 0) from by
      simpa using ((hId.pow 4).const_mul D).const_mul K).eventually_le_const hr
  filter_upwards [hSmall] with u hs
  intro y hy hyB hL N
  let z := trialStrongPoint hy
  let T := H * (K * (D*u^4))^4
  have hT : 0 ≤ T := by unfold T; positivity
  have hWindow' := hWindow hy (by positivity : 0 ≤ D*u^4) hL
  have hMass (b : Space3) :
      |trialEinsteinDensity c N β (Z.localize b z)| ≤ T :=
    hDensity hs N _ (hWindow' b).1 (hWindow' b).2
  let w (b : Space3) := ‖Z.wave b z‖ ^ 2
  have hPair := trialEinsteinTaperedPosition_pair Z hθ (taper_abs hθ₁) hθR z z
  have hw : Integrable w := by simpa only [w,pow_two] using hPair.1
  have hEnergy : (∫ b, w b) ≤ B^2 := by
    have h := hPair.2
    rw [show weakNorm z = normAmp y from weakNorm_physical hy] at h
    simpa only [w,pow_two] using h.trans (mul_le_mul hyB hyB (Real.sqrt_nonneg _) hB.le)
  calc
    _ ≤ ∫ b, T * w b := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hw.const_mul T) (.of_forall fun b => ?_)
      change ‖w b * trialEinsteinDensity c N β (Z.localize b z)‖ ≤ T * w b
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm T,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMass b) (sq_nonneg _)
    _ ≤ T*B^2 := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hEnergy hT
    _ = _ := by unfold T; ring

end QG.Scalar.Fields
