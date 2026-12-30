import QG.Scalar.Fields.Newton.Angular.HighShareScreen
import QG.Scalar.Laboratory.Newton.Densities.NewtonWaveLimit

/-! The wave term of the signed centre derivative at shrinking
strength. Use the original wave pullback, whose adjoint identity
is available on the physical multiplier before normalization. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private CenterWaveLp from QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

private theorem wave_rescale {η θ θ' : Space3 → ℝ} {A R : ℝ}
    {Z : TrialEinsteinCenterOperators η θ θ' A R} (P : TrialEinsteinCenterPullback Z)
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    {d : Space3 → ℝ} {B ρ : ℝ} (hd : trialEinsteinMultiplierBound d B) (hρ : ρ ≠ 0)
    (u : E) {w : CenterWaveLp} (hw : ⇑w =ᵐ[volume] fun b => Z.wave b u) :
    let y := (ρ^6)⁻¹ • P.wavePullback d (ρ • u)
    let p := fun b => (ρ^5)⁻¹ * d b
    (ρ^7)⁻¹ * (∫ b, ‖Z.wave b (ρ • u)‖^2 * d b) = (∫ b, ‖w b‖^2 * p b) ∧
    weakNorm y ^ 2 ≤ (∫ b, ‖w b‖ ^ 2 * p b ^ 2) ∧
      trialWeakPhasePair y u = 2 * ∫ b, ‖w b‖ ^ 2 * p b := by
  intro y p
  obtain ⟨hSize,hPair⟩ := newton_wave_estimate P hθ hθ₁ hθR hd (ρ • u)
  have hMass : (ρ^7)⁻¹ * (∫ b, ‖Z.wave b (ρ • u)‖^2 * d b) =
      ∫ b, ‖w b‖^2 * p b := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hw] with b hb
    simp only [p,hb,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp
  refine ⟨hMass,?_,?_⟩
  · simp only [y,weakNorm,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    refine (mul_le_mul_of_nonneg_left hSize (sq_nonneg ((ρ^6)⁻¹))).trans_eq ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hw] with b hb
    simp only [p,hb,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp
  · rw [← hMass,show trialWeakPhasePair y u =
        (ρ^7)⁻¹ * trialWeakPhasePair (P.wavePullback d (ρ • u)) (ρ • u) by
          simp only [y,map_smul,smul_apply,smul_eq_mul]
          field_simp,hPair]
    ring

/-- Normalized mass and normalized wave contribution for the
actual rescaled windows, at either sign of the strength. -/
theorem high_share_wave (c : Constants) {q K : ℝ} (hq : 1 ≤ q)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (ℓ s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (hCap : ∀ n, s n ≤ K * (j n : ℝ)^2) (hsℓ : ∀ n, s n ≤ ℓ n)
    (hjt : Tendsto j atTop atTop) (hWidth : Tendsto (fun n => ℓ n / s n) atTop atTop)
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, ρ n ≠ 0)
    {d : ℕ → Space3 → ℝ} {D C : ℝ}
    (hBound : ∀ᶠ n in atTop, (∃ B, trialEinsteinMultiplierBound (d n) B) ∧
      ∀ b, |((ρ n)^5)⁻¹ * d n b| ≤ C)
    (hd : ∀ b, Tendsto (fun n => ((ρ n)^5)⁻¹ * d n b) atTop (𝓝 D)) :
    let Z n := highWindowOperators c trialProfiles (j n) (hj n) hq (ℓ n)
      (zero_lt_one.trans_le ((hs n).trans (hsℓ n))) (zero_lt_one.trans_le (hs n))
    ∀ P : ∀ n, TrialEinsteinCenterPullback (Z n),
    Tendsto (fun n => ((ρ n)^7)⁻¹ * ∫ b, ‖(Z n).wave b (ρ n • u n)‖^2 * d n b)
      atTop (𝓝 (strongFree x * D)) ∧
    Tendsto (fun n => weakHilbert (((ρ n)^6)⁻¹ • (P n).wavePullback (d n) (ρ n • u n)))
      atTop (𝓝 (weakHilbert (D • x))) := by
  intro Z P
  obtain ⟨⟨w,w₀,hw,hIso,hWave⟩,_⟩ :=
    high_share_screen_limit c hq j hj ℓ s hs hCap hsℓ hjt hWidth hu
  let p (n : ℕ) (b : Space3) := ((ρ n)^5)⁻¹ * d n b
  let y n := ((ρ n)^6)⁻¹ • (P n).wavePullback (d n) (ρ n • u n)
  have hTest : ∀ᶠ n in atTop,
      ((ρ n)^7)⁻¹ * (∫ b, ‖(Z n).wave b (ρ n • u n)‖^2 * d n b) =
        (∫ b, ‖w n b‖^2 * p n b) ∧
      weakNorm (y n)^2 ≤ (∫ b, ‖w n b‖^2 * p n b ^ 2) ∧
      trialWeakPhasePair (y n) (u n) = 2 * ∫ b, ‖w n b‖^2 * p n b := by
    filter_upwards [hBound,hρ] with n hn hne
    obtain ⟨hθ,hθ₁,hθR,_⟩ :=
      high_window_taper_hypotheses c trialProfiles (j n) (hj n) hq (zero_lt_one.trans_le (hs n))
    exact wave_rescale (P n) hθ (taper_abs hθ₁) hθR hn.1.choose_spec hne (u n) (hWave n)
  have hM : ∀ᶠ n in atTop, AEStronglyMeasurable (p n) volume := by
    filter_upwards [hBound] with n hn
    exact (continuous_const.mul hn.1.choose_spec.1.continuous).aestronglyMeasurable
  have hB : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, |p n b| ≤ C :=
    hBound.mono fun _ h => ae_of_all _ h.2
  constructor
  · rw [strongFree_weakNorm,← hIso]
    exact (newton_intensity_limit w w₀ p hw hM hB (ae_of_all _ hd)).congr'
      (hTest.mono fun _ h => h.1.symm)
  · have h := newton_wave_limit (y := y) (d := p) hu hw hIso hM hB (ae_of_all _ hd)
      (hTest.mono fun _ h => h.2)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [weakNorm,map_sub] using h)

end QG.Scalar.Fields
