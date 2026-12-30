import QG.Scalar.Fields.Newton.Angular.HighThinWave
import QG.Scalar.Fields.Newton.Angular.HighThinIntegral
import QG.Scalar.Fields.Newton.Angular.HighLowWindow
import QG.Scalar.Fields.Newton.Angular.HighDensityWeak
import QG.Scalar.Fields.Newton.Angular.HighGramWeak
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterContinuity

/-! The actual center mass and Grams have thin Fourier directional bounds. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair centerPair_apply localDensity localDensityDeriv intensity
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private gramDensity_weak from QG.Scalar.Fields.Newton.Angular.HighGramWeak
open private positionBump_compactSupport positionBump_abs_le_one
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- On a common strong ball, the actual Taylor and weighted Gram center
derivatives gain the square root of the support volume of the direction.
The price can depend on the installed aperture and tapers. -/
theorem high_thin_center (c : Constants) :
    ∃ r : ℝ, 0 < r ∧ ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ}
      (Z : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {β : ℝ} {y : Amp}, 0 ≤ β → β ≤ r →
        X 2 y → ‖newtonPoint y‖ ≤ r → weakNorm (newtonPoint y) ≤ 1 →
        ∀ {A : Set Space3} {v : Amp}, MeasurableSet A → volume A < ⊤ →
          X 2 v → (∀ k ∉ A, v k = 0) →
          |fderiv ℝ (trialEinsteinCenterMass Z c N β) (newtonPoint y) (newtonPoint v)| ≤
            C * Real.sqrt (volume.real A) * normAmp v ∧
          ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hW : ∀ k, |w k| ≤ M),
            |fderiv ℝ (newtonCenterGram Z hw hW) (newtonPoint y) (newtonPoint v)| ≤
              C * M * Real.sqrt (volume.real A) * normAmp v := by
  obtain ⟨r₀, H, hr₀, hH, hDensity⟩ := high_density_weak c
  obtain ⟨K, hK, hWindow⟩ := high_low_window
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨r₀ / K, div_pos hr₀ hK₀, ?_⟩
  intro θ θ' ℓ R Z hℓ hθ hθ₁ hθR hθ' hθ'₁
  obtain ⟨V, hV, hThin⟩ := high_thin_wave Z hθ hθ₁ hθ'₁
  obtain ⟨L, hL, hIntegral⟩ := high_thin_integral Z hℓ hθ hθ₁ hθR hθ' hθ'₁
  let B := H * r₀
  let C := L * V * max B 4
  have hB : 0 < B := mul_pos hH hr₀
  refine ⟨C, mul_pos (mul_pos hL hV) (hB.trans_le (le_max_left _ _)), ?_⟩
  have hBump := trialPositionBump_contDiff 2
  have hU := trialEinsteinInstalledWave_continuous Z hθ hθ₁ hθR
  have hZ := trialEinsteinInstalledLocalizer_continuous Z hBump positionBump_compactSupport
    positionBump_abs_le_one hℓ hθ hθ₁ hθR hθ' hθ'₁
  have hStrong (p : Space3) : ‖Z.localize p‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hK₀.le
    intro z
    obtain ⟨g, hg, he⟩ := freeSpace_realize z.property
    have hz : newtonPoint g = z := (newton_point_eq hg).trans (Subtype.ext he)
    obtain ⟨_, _, _, _, hLoc⟩ := hWindow Z hℓ hθ hθ₁ hθR hθ' hθ'₁ hg
    simpa only [hz] using (hLoc p).1
  have hWave (u x : E) := trialEinsteinTaperedPosition_pair Z hθ (taper_abs hθ₁) hθR u x
  have hWaveStrong (u x : E) : (∫ b, ‖Z.wave b u‖ * ‖Z.wave b x‖) ≤
      ‖weakHilbert‖ ^ 2 * ‖u‖ * ‖x‖ :=
    (hWave u x).2.trans ((mul_le_mul (weakHilbert.le_opNorm u) (weakHilbert.le_opNorm x)
      (weakNorm_nonneg x) (by positivity)).trans_eq (by ring))
  intro N β y hβ hβr hy hyr hyWeak A v hA hFinite hv hSupport
  let x := newtonPoint y
  let z := newtonPoint v
  let T := Real.sqrt (volume.real A) * normAmp v
  let P := V * T
  have hT : 0 ≤ T := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hP : 0 ≤ P := mul_nonneg hV.le hT
  have hThinWave (b : Space3) : ‖Z.wave b z‖ ≤ P := (hThin hv hA hFinite hSupport b).1
  have hThinLoc (b : Space3) : weakNorm (Z.localize b z) ≤ P := (hThin hv hA hFinite hSupport b).2
  obtain ⟨_, _, _, _, hLoc⟩ := hWindow Z hℓ hθ hθ₁ hθR hθ' hθ'₁ hy
  have hWeak (p : Space3) : weakNorm (Z.localize p x) ≤ 1 := (hLoc p).2.1.trans hyWeak
  have hScale : K * (r₀ / K) = r₀ := by rw [mul_comm, div_mul_cancel₀ _ hK₀.ne']
  have hBase (p : Space3) : ‖Z.localize p x‖ ≤ r₀ :=
    ((hLoc p).1.trans (mul_le_mul_of_nonneg_left hyr hK₀.le)).trans_eq hScale
  have hβ₀ : β ≤ r₀ := hβr.trans ((le_mul_of_one_le_left (div_nonneg hr₀.le hK₀.le) hK).trans_eq hScale)
  have hPower (p : Space3) : weakNorm (Z.localize p x) ^ 4 ≤ weakNorm (Z.localize p x) := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (weakNorm_nonneg _) (pow_le_one₀ (weakNorm_nonneg _) (hWeak p))
  constructor
  · let f (p : Space3) := localDensity c N β (Z.localize p) x
    let a (p : Space3) := localDensityDeriv c N β (Z.localize p) x z
    have hf : Measurable f :=
      ((show Differentiable ℝ (trialEinsteinDensity c N β) from fun p =>
        (trialEinsteinDensity_hasFDerivAt c N β p).differentiableAt).continuous.comp (hZ x)).measurable
    have hfBound (p : Space3) : |f p| ≤ B * weakNorm (Z.localize p x) :=
      (hDensity N (Z.localize p x) hβ hβ₀ (hBase p) le_rfl le_rfl).1.trans
        (mul_le_mul_of_nonneg_left (hPower p) hB.le)
    have ha (p : Space3) : |a p| ≤ B * P := by
      have h := (hDensity N (Z.localize p x) hβ hβ₀ (hBase p) le_rfl (hWeak p)).2.1
        (Z.localize p z)
      rw [(trialEinsteinDensity_hasFDerivAt c N β (Z.localize p x)).fderiv, one_pow, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hThinLoc p) hB.le)
    have hI := hIntegral x z hyWeak hB.le hP hThinWave f a hf hfBound ha
    have hDeriv := (trialEinsteinCenterMass_fderiv_of_centerContractions Z c N β hStrong
      (fun u x => (hWave u x).1) hWaveStrong
      (fun n _ u => (trialEinsteinCenterTerm_continuous Z c hU hZ n u).aestronglyMeasurable)
      (fun u => (trialEinsteinCenterBias_continuous Z hU hZ β u).aestronglyMeasurable) x z z).1
    change |fderiv ℝ (trialEinsteinCenterMass Z c N β) x z| ≤ _
    rw [hDeriv]
    calc
      _ ≤ L * B * P := by
        simpa only [trialEinsteinCenterDeriv, intensity, add_apply, smul_apply, smul_eq_mul, f, a] using hI
      _ = (L * V * B) * T := by dsimp only [P]; ring
      _ ≤ C * T := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hT
      _ = _ := by dsimp only [T]; ring
  · intro w M hw hW
    have hM := (abs_nonneg _).trans (hW 0)
    let f (p : Space3) := newtonGramDensity hw hW (Z.localize p x)
    let a (p : Space3) := trialWeakPhasePair (newtonGramDensityGradient hw hW (Z.localize p x))
      (Z.localize p z)
    have hf : Measurable f :=
      ((show Differentiable ℝ (newtonGramDensity hw hW) from fun p =>
        (newtonGramDensity_hasFDerivAt hw hW p).differentiableAt).continuous.comp (hZ x)).measurable
    have hfBound (p : Space3) : |f p| ≤ (4 * M) * weakNorm (Z.localize p x) := by
      refine (gramDensity_weak hw hW (Z.localize p x) le_rfl).1.trans ?_
      exact mul_le_mul (le_mul_of_one_le_left hM (by norm_num)) (hPower p)
        (pow_nonneg (weakNorm_nonneg _) _) (by positivity)
    have ha (p : Space3) : |a p| ≤ (4 * M) * P := by
      have h := (gramDensity_weak hw hW (Z.localize p x) (hWeak p)).2.1 (Z.localize p z)
      rw [one_pow, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hThinLoc p) (by positivity))
    have hI := hIntegral x z hyWeak (by positivity : 0 ≤ 4 * M) hP hThinWave f a hf hfBound ha
    change |fderiv ℝ (newtonCenterGram Z hw hW) x z| ≤ _
    rw [(newtonCenterGram_fderiv_integrals Z hw hW hBump positionBump_compactSupport
      positionBump_abs_le_one hℓ hθ hθ₁ hθR hθ' hθ'₁ x z z).1]
    calc
      _ ≤ L * (4 * M) * P := by
        simpa only [newtonCenterGramDeriv_apply, centerPair_apply, f, a] using hI
      _ = (L * V * 4) * M * T := by dsimp only [P]; ring
      _ ≤ C * M * T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hM) hT
      _ = _ := by dsimp only [T]; ring

end QG.Scalar.Fields
