import QG.Scalar.Laboratory.Newton.Densities.NewtonGramIntegral
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensityBounds
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian

/-! Uniform value and weak Hessian bounds for installed weighted center Grams. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private centerPair_abs abs_add_four from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterHessian
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

private abbrev GramPhase := ↥freeSpace

private local instance : NormedAddCommGroup (GramPhase →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (GramPhase →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- For a fixed window, the bound is uniform over the installed taper pair,
window scale, weight, and strong ball. The Hessian uses two physical weak directions. -/
theorem newtonCenterGram_price {η : Space3 → ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {θ θ' : Space3 → ℝ} {A R : ℝ}
      (L : TrialEinsteinCenterOperators η θ θ' A R),
      1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
        {t : ℝ} (x : GramPhase), ‖x‖ ≤ t →
        |newtonCenterGram L hw hwC x| ≤ C * M * t ^ 6 ∧
        ∀ u v, |fderiv ℝ (fderiv ℝ (newtonCenterGram L hw hwC)) x u v| ≤
          C * M * t ^ 4 * weakNorm u * weakNorm v := by
  obtain ⟨K, hK, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨B, hB, hDensity⟩ := newtonGramDensity_bounds
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let W := ‖weakHilbert‖ + 1
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let P := B * K ^ 4
  let Q := 2 * W * B * K ^ 3
  let S := B * K ^ 2
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  let CV := P * W ^ 2
  let CH := S * W ^ 2 + 4 * Q * W + 2 * P
  let C := CV + CH + 1
  have hCV : 0 ≤ CV := by dsimp only [CV]; positivity
  have hCH : 0 ≤ CH := by dsimp only [CH]; positivity
  have hVC : CV ≤ C := by dsimp only [C]; linarith
  have hHC : CH ≤ C := by dsimp only [C]; linarith
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro θ θ' A R L hA hθ hθ₁ hθR hθ' hθ'₁ w M hw hwC t x hxt
  obtain ⟨_, hLoc⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have ht : 0 ≤ t := (norm_nonneg _).trans hxt
  have hWeak (z : GramPhase) : weakNorm z ≤ W * ‖z‖ :=
    (weakHilbert.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hxw : weakNorm x ≤ W * t := (hWeak x).trans (mul_le_mul_of_nonneg_left hxt hW)
  have hx₀ := weakNorm_nonneg x
  have hLocStrong (b : Space3) : ‖L.localize b x‖ ≤ K * t :=
    ((L.localize b).le_opNorm x).trans (mul_le_mul (hLoc b).1 hxt (norm_nonneg _) hK₀)
  have hLocWeak (b : Space3) (z : GramPhase) : weakNorm (L.localize b z) ≤ weakNorm z :=
    (hLoc b).2.2 z
  have hVal (b : Space3) : |newtonGramDensity hw hwC (L.localize b x)| ≤ P * M * t ^ 4 :=
    ((hDensity hw hwC _ (hLocStrong b)).1).trans_eq (by dsimp only [P]; ring)
  have hDeriv (b : Space3) (u : GramPhase) :
      |trialWeakPhasePair (newtonGramDensityGradient hw hwC (L.localize b x)) (L.localize b u)| ≤
        Q * M * t ^ 3 * weakNorm u := by
    have hg := (hWeak _).trans
      (mul_le_mul_of_nonneg_left (hDensity hw hwC _ (hLocStrong b)).2.1 hW)
    calc
      _ ≤ 2 * (weakNorm (newtonGramDensityGradient hw hwC (L.localize b x)) *
          weakNorm (L.localize b u)) := weakPair_abs _ _
      _ ≤ 2 * ((W * (B * M * (K * t) ^ 3)) * weakNorm u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hg (hLocWeak b u) (weakNorm_nonneg _) (by positivity))
          (by norm_num)
      _ = _ := by dsimp only [Q]; ring
  have hHess (b : Space3) (u v : GramPhase) :
      |fderiv ℝ (fderiv ℝ (newtonGramDensity hw hwC))
        (L.localize b x) (L.localize b u) (L.localize b v)| ≤
        S * M * t ^ 2 * weakNorm u * weakNorm v := by
    have hb := (hDensity hw hwC _ (hLocStrong b)).2.2 (L.localize b u) (L.localize b v)
    refine hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hLocWeak b u) (by positivity))
      (hLocWeak b v) (weakNorm_nonneg _) (mul_nonneg (by positivity) (weakNorm_nonneg u))).trans_eq ?_)
    dsimp only [S]
    ring
  let waveProd (u v : GramPhase) (b : Space3) := ‖L.wave b u‖ * ‖L.wave b v‖
  have hWave (u v : GramPhase) : Integrable (waveProd u v) ∧
      (∫ b, waveProd u v b) ≤ weakNorm u * weakNorm v :=
    trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR u v
  have hPair (b : Space3) (u v : GramPhase) :
      |2 * ⟪L.wave b u, L.wave b v⟫_ℝ| ≤ 2 * waveProd u v b := by
    rw [← centerPair_apply]
    exact centerPair_abs _ _ _
  constructor
  · change |∫ b, newtonCenterGramIntegrand L hw hwC x b| ≤ _
    let V := P * M * t ^ 4
    have hV : 0 ≤ V := by dsimp only [V]; positivity
    calc
      _ ≤ ∫ b, V * waveProd x x b := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((hWave x x).1.const_mul V) (.of_forall fun b => ?_)
        rw [newtonCenterGramIntegrand, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        simpa only [waveProd, pow_two, mul_comm V] using
          mul_le_mul_of_nonneg_left (hVal b) (sq_nonneg ‖L.wave b x‖)
      _ = V * (∫ b, waveProd x x b) := integral_const_mul _ _
      _ ≤ V * ((W * t) * (W * t)) := mul_le_mul_of_nonneg_left
        ((hWave x x).2.trans (mul_le_mul hxw hxw hx₀ (by positivity))) hV
      _ = CV * M * t ^ 6 := by dsimp only [V, CV]; ring
      _ ≤ C * M * t ^ 6 := by gcongr
  intro u v
  have hu := weakNorm_nonneg u
  have hv := weakNorm_nonneg v
  rw [(newtonCenterGram_fderiv_integrals L hw hwC hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁ x u v).2]
  let a₁ := S * M * t ^ 2 * weakNorm u * weakNorm v
  let a₂ := 2 * (Q * M * t ^ 3 * weakNorm v)
  let a₃ := 2 * (P * M * t ^ 4)
  let a₄ := 2 * (Q * M * t ^ 3 * weakNorm u)
  let f₁ (b : Space3) := a₁ * waveProd x x b
  let f₂ (b : Space3) := a₂ * waveProd x u b
  let f₃ (b : Space3) := a₃ * waveProd u v b
  let f₄ (b : Space3) := a₄ * waveProd x v b
  have hI₁ : Integrable f₁ := (hWave x x).1.const_mul a₁
  have hI₂ : Integrable f₂ := (hWave x u).1.const_mul a₂
  have hI₃ : Integrable f₃ := (hWave u v).1.const_mul a₃
  have hI₄ : Integrable f₄ := (hWave x v).1.const_mul a₄
  have hPoint (b : Space3) :
      ‖newtonCenterGramHessian L hw hwC x b u v‖ ≤ (f₁ + f₂ + f₃ + f₄) b := by
    rw [Real.norm_eq_abs, newtonCenterGramHessian_apply]
    apply (abs_add_four _ _ _ _).trans
    simp only [abs_mul, abs_of_nonneg (sq_nonneg ‖L.wave b x‖)]
    have h₁ := mul_le_mul_of_nonneg_left (hHess b u v) (sq_nonneg ‖L.wave b x‖)
    have h₂ := mul_le_mul (hPair b x u) (hDeriv b v) (abs_nonneg _)
      (by dsimp only [waveProd]; positivity)
    have h₃ := mul_le_mul (hVal b) (hPair b u v) (abs_nonneg _) (by positivity)
    have h₄ := mul_le_mul (hDeriv b u) (hPair b x v) (abs_nonneg _) (by positivity)
    simp only [abs_mul] at h₂ h₃ h₄
    refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq ?_
    simp only [Pi.add_apply, f₁, f₂, f₃, f₄, a₁, a₂, a₃, a₄, waveProd]
    ring
  calc
    _ ≤ ∫ b, (f₁ + f₂ + f₃ + f₄) b := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (((hI₁.add hI₂).add hI₃).add hI₄) (.of_forall hPoint)
    _ = a₁ * (∫ b, waveProd x x b) + a₂ * (∫ b, waveProd x u b) +
        a₃ * (∫ b, waveProd u v b) + a₄ * (∫ b, waveProd x v b) := by
      rw [integral_add' ((hI₁.add hI₂).add hI₃) hI₄, integral_add' (hI₁.add hI₂) hI₃,
        integral_add' hI₁ hI₂]
      simp only [f₁, f₂, f₃, f₄, integral_const_mul]
    _ ≤ a₁ * (weakNorm x * weakNorm x) + a₂ * (weakNorm x * weakNorm u) +
        a₃ * (weakNorm u * weakNorm v) + a₄ * (weakNorm x * weakNorm v) :=
      add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (hWave x x).2 (by dsimp only [a₁]; positivity))
          (mul_le_mul_of_nonneg_left (hWave x u).2 (by dsimp only [a₂]; positivity)))
        (mul_le_mul_of_nonneg_left (hWave u v).2 (by dsimp only [a₃]; positivity)))
        (mul_le_mul_of_nonneg_left (hWave x v).2 (by dsimp only [a₄]; positivity))
    _ = (S * M * t ^ 2 * weakNorm x ^ 2 + 4 * Q * M * t ^ 3 * weakNorm x + 2 * P * M * t ^ 4) *
        weakNorm u * weakNorm v := by dsimp only [a₁, a₂, a₃, a₄]; ring
    _ ≤ (S * M * t ^ 2 * (W * t) ^ 2 + 4 * Q * M * t ^ 3 * (W * t) + 2 * P * M * t ^ 4) *
        weakNorm u * weakNorm v := by gcongr
    _ = CH * M * t ^ 4 * weakNorm u * weakNorm v := by dsimp only [CH]; ring
    _ ≤ C * M * t ^ 4 * weakNorm u * weakNorm v := by gcongr

end QG.Scalar.Laboratory
