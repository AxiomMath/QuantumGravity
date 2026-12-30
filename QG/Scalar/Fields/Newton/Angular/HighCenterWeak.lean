import QG.Scalar.Fields.Newton.Angular.HighDensityWeak
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

/-! The weak density estimates give a mixed strong and weak bound on the
Hessian of the physical center mass. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private localDensity localDensityDeriv intensity
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private centerPair_abs abs_add_four
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterHessian
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_abs_le_one positionBump_compactSupport
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- For physical center operators the mass Hessian is bounded uniformly in
the retained degree, the width, the cut radius, and the admissible tapers. -/
theorem high_center_weak
    (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {θ θ' : Space3 → ℝ} {A R : ℝ}
        (L : TrialEinsteinCenterOperators trialPositionBump θ θ' A R),
        1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
        (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
        Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
        ∀ (N : ℕ) {t d β : ℝ} (z : ↥freeSpace),
          0 ≤ β → β ≤ t → ‖z‖ ≤ t → t ≤ r → weakNorm z ≤ d →
          ∀ v w, |fderiv ℝ (fderiv ℝ (trialEinsteinCenterMass L c N β)) z v w| ≤
            C * t * d ^ 4 * weakNorm v * weakNorm w := by
  obtain ⟨r, B, hr, hB, hDensityBound⟩ := high_density_weak c
  have hBump := trialPositionBump_contDiff 2
  obtain ⟨K, hK, hInstalled⟩ :=
    trialEinsteinInstalledLocalizer_bounds hBump positionBump_compactSupport positionBump_abs_le_one
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨r / K, 7 * B * K, div_pos hr hKPos, by positivity, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ N t d β z hβ hβt hzt htr hzd v w
  obtain ⟨_, hLoc⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  have hStrong (b : Space3) : ‖L.localize b‖ ≤ K := (hLoc b).1
  have hWeak (b : Space3) (x : E) : weakNorm (L.localize b x) ≤ weakNorm x :=
    (hLoc b).2.2 x
  have hWave (u x : E) := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR u x
  have hWaveStrong (u x : E) : (∫ b, ‖L.wave b u‖ * ‖L.wave b x‖) ≤
      ‖weakHilbert‖ ^ 2 * ‖u‖ * ‖x‖ := by
    refine (hWave u x).2.trans ?_
    exact (mul_le_mul (weakHilbert.le_opNorm u) (weakHilbert.le_opNorm x)
      (weakNorm_nonneg x) (by positivity)).trans_eq (by ring)
  have hU := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR
  have hKc := trialEinsteinInstalledLocalizer_continuous L hBump positionBump_compactSupport
    positionBump_abs_le_one hA hθ hθ₁ hθR hθ' hθ'₁
  rw [trialEinsteinCenterMass_hessian_of_continuous c L hU hKc hStrong
    (fun u x => (hWave u x).1) hWaveStrong N β z v w]
  have ht : 0 ≤ t := hβ.trans hβt
  have hd : 0 ≤ d := (weakNorm_nonneg z).trans hzd
  have hv := weakNorm_nonneg v
  have hw := weakNorm_nonneg w
  have hScaled : K * t ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hKPos).mp htr
  have hβScaled : β ≤ K * t := hβt.trans (le_mul_of_one_le_left ht hK)
  have hLocalDensity (b : Space3) :=
    hDensityBound N (L.localize b z) hβ hβScaled
      ((L.localize b).le_opNorm z |>.trans
        (mul_le_mul (hStrong b) hzt (norm_nonneg _) hKPos.le))
      hScaled ((hWeak b z).trans hzd)
  let M := B * (K * t)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hValue (b : Space3) : |localDensity c N β (L.localize b) z| ≤ M * d ^ 4 :=
    (hLocalDensity b).1
  have hDeriv (b : Space3) (u : E) :
      |localDensityDeriv c N β (L.localize b) z u| ≤ M * d ^ 3 * weakNorm u := by
    have he : localDensityDeriv c N β (L.localize b) z u =
        fderiv ℝ (trialEinsteinDensity c N β) (L.localize b z) (L.localize b u) := by
      rw [(trialEinsteinDensity_hasFDerivAt c N β (L.localize b z)).fderiv]
      rfl
    rw [he]
    exact ((hLocalDensity b).2.1 (L.localize b u)).trans
      (mul_le_mul_of_nonneg_left (hWeak b u) (by positivity))
  have hSecond (b : Space3) :
      |fderiv ℝ (fderiv ℝ (trialEinsteinDensity c N β))
        (L.localize b z) (L.localize b v) (L.localize b w)| ≤
        M * d ^ 2 * weakNorm v * weakNorm w := by
    exact ((hLocalDensity b).2.2 _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hWeak b v) (by positivity))
        (hWeak b w) (weakNorm_nonneg _) (by positivity))
  let u (x : E) (b : Space3) := ‖L.wave b x‖
  let a₁ := M * d ^ 2 * weakNorm v * weakNorm w
  let a₂ := 2 * (M * d ^ 3 * weakNorm w)
  let a₃ := 2 * (M * d ^ 4)
  let a₄ := 2 * (M * d ^ 3 * weakNorm v)
  let f₁ (b : Space3) := a₁ * (u z b * u z b)
  let f₂ (b : Space3) := a₂ * (u z b * u v b)
  let f₃ (b : Space3) := a₃ * (u v b * u w b)
  let f₄ (b : Space3) := a₄ * (u z b * u w b)
  have hp (b : Space3) : |trialEinsteinCenterHessian L c N β z b v w| ≤
      (f₁ + f₂ + f₃ + f₄) b := by
    rw [trialEinsteinCenterHessian_apply]
    apply (abs_add_four _ _ _ _).trans
    simp only [abs_mul, intensity, abs_of_nonneg (sq_nonneg (‖L.wave b z‖))]
    have h₁ := mul_le_mul_of_nonneg_left (hSecond b) (sq_nonneg (u z b))
    have h₂ := mul_le_mul (centerPair_abs (L.wave b) z v) (hDeriv b w)
      (abs_nonneg _) (by positivity)
    have h₃ := mul_le_mul (hValue b) (centerPair_abs (L.wave b) v w)
      (abs_nonneg _) (by positivity)
    have h₄ := mul_le_mul (hDeriv b v) (centerPair_abs (L.wave b) z w)
      (abs_nonneg _) (by positivity)
    refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq ?_
    simp only [Pi.add_apply, f₁, f₂, f₃, f₄, a₁, a₂, a₃, a₄, u]
    ring
  have hi₁ : Integrable f₁ := (hWave z z).1.const_mul a₁
  have hi₂ : Integrable f₂ := (hWave z v).1.const_mul a₂
  have hi₃ : Integrable f₃ := (hWave v w).1.const_mul a₃
  have hi₄ : Integrable f₄ := (hWave z w).1.const_mul a₄
  have hi := ((hi₁.add hi₂).add hi₃).add hi₄
  have hMeas : AEStronglyMeasurable
      (fun b => trialEinsteinCenterHessian L c N β z b v w) volume :=
    (trialEinsteinCenterHessian_continuous c L hU hKc N β z v w).aestronglyMeasurable
  have hNorm (b : Space3) : ‖trialEinsteinCenterHessian L c N β z b v w‖ ≤
      (f₁ + f₂ + f₃ + f₄) b := by simpa only [Real.norm_eq_abs] using hp b
  have hiH := hi.mono' hMeas (ae_of_all _ hNorm)
  have hzz : (∫ b, u z b * u z b) ≤ d * d :=
    (hWave z z).2.trans (mul_le_mul hzd hzd (weakNorm_nonneg _) hd)
  have hzv : (∫ b, u z b * u v b) ≤ d * weakNorm v :=
    (hWave z v).2.trans (mul_le_mul_of_nonneg_right hzd hv)
  have hzw : (∫ b, u z b * u w b) ≤ d * weakNorm w :=
    (hWave z w).2.trans (mul_le_mul_of_nonneg_right hzd hw)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ b, ‖trialEinsteinCenterHessian L c N β z b v w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ b, (f₁ + f₂ + f₃ + f₄) b := integral_mono hiH.norm hi hNorm
    _ = a₁ * (∫ b, u z b * u z b) + a₂ * (∫ b, u z b * u v b) +
        a₃ * (∫ b, u v b * u w b) + a₄ * (∫ b, u z b * u w b) := by
      calc
        _ = (∫ b, (f₁ + f₂ + f₃) b) + ∫ b, f₄ b :=
          integral_add ((hi₁.add hi₂).add hi₃) hi₄
        _ = ((∫ b, (f₁ + f₂) b) + ∫ b, f₃ b) + ∫ b, f₄ b :=
          congrArg (· + ∫ b, f₄ b) (integral_add (hi₁.add hi₂) hi₃)
        _ = (((∫ b, f₁ b) + ∫ b, f₂ b) + ∫ b, f₃ b) + ∫ b, f₄ b :=
          congrArg (fun q => (q + ∫ b, f₃ b) + ∫ b, f₄ b) (integral_add hi₁ hi₂)
        _ = _ := by simp only [f₁, f₂, f₃, f₄, integral_const_mul]
    _ ≤ a₁ * (d * d) + a₂ * (d * weakNorm v) + a₃ * (weakNorm v * weakNorm w) +
        a₄ * (d * weakNorm w) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hzz (by dsimp [a₁]; positivity))
        (mul_le_mul_of_nonneg_left hzv (by dsimp [a₂]; positivity)))
        (mul_le_mul_of_nonneg_left (hWave v w).2 (by dsimp [a₃]; positivity)))
        (mul_le_mul_of_nonneg_left hzw (by dsimp [a₄]; positivity))
    _ = _ := by dsimp [a₁, a₂, a₃, a₄, M]; ring

end QG.Scalar.Fields
