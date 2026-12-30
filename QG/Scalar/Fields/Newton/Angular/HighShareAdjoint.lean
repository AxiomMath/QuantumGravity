import QG.Scalar.Fields.Newton.Angular.HighShareDensity
import QG.Scalar.Fields.Newton.Angular.HighShareScreen
import QG.Scalar.Laboratory.Newton.Localizers.NewtonAdjointLimit
import QG.Scalar.Laboratory.Newton.Localizers.NewtonIntensityGradient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian

/-! The integrated localizer-adjoint gradient at shrinking incident strength. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private localizeGradient from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
open private intensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private positionBump_abs_le_one positionBump_compactSupport
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace

/-- The degree-six integrated adjoint term converges in the physical
weak norm on the rescaled lower-edge windows. -/
theorem high_share_adjoint (c : Constants) {q K : ℝ} (hq : 1 ≤ q)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (ℓ s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hCap : ∀ n, s n ≤ K * (j n : ℝ)^2) (hsℓ : ∀ n, s n ≤ ℓ n)
    (hjt : Tendsto j atTop atTop) (hWidth : Tendsto (fun n => ℓ n / s n) atTop atTop)
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    {ρ β : ℕ → ℝ} {N : ℕ → ℕ} (hρ : ∀ᶠ n in atTop, ρ n ≠ 0)
    (ht : Tendsto ρ atTop (𝓝 0)) (hN : Tendsto N atTop atTop)
    (hβ : Tendsto (fun n => β n / ρ n) atTop (𝓝 0))
    (hβ₀ : ∀ᶠ n in atTop, 0 ≤ β n) :
    let Z n := highWindowOperators c trialProfiles (j n) (hj n) hq (ℓ n)
      (zero_lt_one.trans_le ((hs n).trans (hsℓ n))) (zero_lt_one.trans_le (hs n))
    ∀ P : ∀ n, TrialEinsteinCenterPullback (Z n),
      (∀ᶠ n in atTop, AEStronglyMeasurable (fun b => (P n).localizeAdjoint b
        (trialEinsteinDensityGradient c (N n) (β n) ((Z n).localize b (ρ n • u n)))) volume) →
      (∀ᶠ n in atTop, Integrable (localizeGradient (P n) c (N n) (β n) (ρ n • u n)) volume) →
      Tendsto (fun n => weakHilbert (((ρ n)^6)⁻¹ •
        ∫ b, localizeGradient (P n) c (N n) (β n) (ρ n • u n) b)) atTop
        (𝓝 (weakHilbert (strongFree x • (strongFree x • highQuadratic c x + highCubic c x • x)))) := by
  intro Z P hMeas hInt
  obtain ⟨⟨w, w₀, hw, hIso, hWave⟩, hLoc⟩ :=
    high_share_screen_limit c hq j hj ℓ s hs hCap hsℓ hjt hWidth hu
  have hFixed (b : Space3) (v : E) : Tendsto (fun n => (Z n).localize b v) atTop (𝓝 v) :=
    (high_share_screen_limit c hq j hj ℓ s hs hCap hsℓ hjt hWidth
      (u := fun _ => v) tendsto_const_nhds).2 b
  obtain ⟨M, hM, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one
  have hWindow (n : ℕ) (b : Space3) : ‖(Z n).localize b‖ ≤ M ∧
      ∀ v, weakNorm ((Z n).localize b v) ≤ weakNorm v := by
    have hs₀ := zero_lt_one.trans_le (hs n)
    obtain ⟨hθ, hθ₁, hθR, hθ', hθ'₁, _⟩ :=
      high_window_taper_hypotheses c trialProfiles (j n) (hj n) hq hs₀
    obtain ⟨_, h⟩ := hInstalled (Z n) ((one_le_div hs₀).mpr (hsℓ n))
      hθ hθ₁ hθR hθ' hθ'₁
    exact ⟨(h b).1, (h b).2.2⟩
  let G (n : ℕ) (b : Space3) := ((ρ n)^4)⁻¹ •
    trialEinsteinDensityGradient c (N n) (β n) ((Z n).localize b (ρ n • u n))
  let D (n : ℕ) (b : Space3) := (P n).localizeAdjoint b (G n b)
  let g₀ := strongFree x • highQuadratic c x + highCubic c x • x
  have hPoint (b : Space3) : Tendsto (fun n => weakNorm (D n b - g₀)) atTop (𝓝 0) := by
    have hGrad : Tendsto (fun n => G n b) atTop (𝓝 g₀) := by
      simpa only [G, g₀, map_smul] using
        high_share_density_gradient_limit c hρ ht hN (hLoc b) hβ
    exact newton_adjoint_limit (fun n => (P n).localize_identity b)
      (fun n => (hWindow n b).2) (hFixed b) hGrad
  have hDMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (D n) volume :=
    hMeas.mono fun n hn => by
      simpa only [D, G, map_smul, Pi.smul_def] using hn.const_smul (((ρ n)^4)⁻¹)
  obtain ⟨r, C, hr, _, hDensity⟩ := trialEinsteinDensity_bounds c
  let B := 1 + M * (‖x‖ + 1)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hB : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg hM₀ (by positivity))
  have hScale : Tendsto (fun n => |ρ n| * B) atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using ht.abs.mul_const B
  have hRatio : Tendsto (fun n => |β n / ρ n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hβ.abs
  have hDBound : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, weakNorm (D n b) ≤ ‖weakHilbert‖ * (C * B ^ 4) := by
    filter_upwards [hρ, hβ₀, hRatio.eventually_lt_const zero_lt_one,
      hu.norm.eventually_lt_const (lt_add_of_pos_right ‖x‖ zero_lt_one),
      hScale.eventually_lt_const hr] with n hn hβn hRatioN huN hScaleN
    have hβSmall : β n ≤ |ρ n| * B := by
      rw [abs_div, abs_of_nonneg hβn] at hRatioN
      have hβρ : β n ≤ |ρ n| := by
        simpa only [one_mul] using (div_le_iff₀ (abs_pos.mpr hn)).mp hRatioN.le
      exact hβρ.trans (le_mul_of_one_le_right (abs_nonneg _) hB)
    refine ae_of_all _ fun b => ?_
    have hLocal : ‖(Z n).localize b (ρ n • u n)‖ ≤ |ρ n| * B := by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ‖(Z n).localize b‖ * ‖u n‖ := ((Z n).localize b).le_opNorm (u n)
        _ ≤ M * (‖x‖ + 1) := mul_le_mul (hWindow n b).1 huN.le (norm_nonneg _) hM₀
        _ ≤ B := le_add_of_nonneg_left zero_le_one
    have hGrad := (hDensity (N n) (|ρ n| * B) (β n) _ hβn hβSmall hLocal hScaleN.le).2.1
    have hG : ‖G n b‖ ≤ C * B ^ 4 := by
      dsimp only [G]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
      calc
        _ ≤ (|ρ n| ^ 4)⁻¹ * (C * (|ρ n| * B) ^ 4) :=
          mul_le_mul_of_nonneg_left hGrad (by positivity)
        _ = _ := by rw [mul_pow]; field_simp [abs_ne_zero.mpr hn]
    calc
      _ ≤ weakNorm (G n b) :=
        newton_adjoint_contraction ((P n).localize_identity b) (hWindow n b).2 (G n b)
      _ ≤ ‖weakHilbert‖ * ‖G n b‖ := weakHilbert.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hG weakHilbert.opNorm_nonneg
  have hRescale : ∀ᶠ n in atTop, ∀ᵐ b ∂volume,
      ‖w n b‖ ^ 2 • D n b = ((ρ n)^6)⁻¹ • localizeGradient (P n) c (N n) (β n) (ρ n • u n) b := by
    filter_upwards [hρ] with n hn
    filter_upwards [hWave n] with b hb
    have hb' : w n b = (Z n).wave b (u n) := hb
    simp only [hb', D, G, localizeGradient, intensity, map_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, smul_smul]
    congr 1
    field_simp [hn]
  have hDInt : ∀ᶠ n in atTop, Integrable (fun b => ‖w n b‖ ^ 2 • D n b) volume := by
    filter_upwards [hInt, hRescale] with n hn he
    exact (hn.smul (((ρ n)^6)⁻¹)).congr (Filter.EventuallyEq.symm he)
  have hLimit := newton_intensity_gradient w w₀ D hw hDMeas hDBound (ae_of_all _ hPoint) hDInt
  rw [hIso, ← strongFree_weakNorm] at hLimit
  simp only [weakNorm, map_sub] at hLimit
  refine tendsto_iff_norm_sub_tendsto_zero.2 (hLimit.congr' ?_)
  filter_upwards [hRescale] with n hn
  rw [integral_congr_ae hn, integral_smul]

end QG.Scalar.Fields
