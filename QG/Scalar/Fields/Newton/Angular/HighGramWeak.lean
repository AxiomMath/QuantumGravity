import QG.Scalar.Laboratory.Newton.Densities.NewtonGramHessian
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramIncrements

/-! Weak-radius bounds and the homogeneous coefficient of the installed removal Gram. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private realMultiplier realMultiplier_symmetric realMultiplier_norm_le
  from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private gramWeight from QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_nonneg weakPair_abs symmetric_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private centerPair_abs abs_add_four from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterHessian
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev GramPhase := ↥freeSpace

private local instance : NormedAddCommGroup (GramPhase →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (GramPhase →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private theorem gramDensity_weak {w : Space3 → ℝ} {M : ℝ}
    (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
    (z : GramPhase) {d : ℝ} (hz : weakNorm z ≤ d) :
    |newtonGramDensity hw hwC z| ≤ M * d ^ 4 ∧
    (∀ u, |trialWeakPhasePair (newtonGramDensityGradient hw hwC z) u| ≤
      4 * M * d ^ 3 * weakNorm u) ∧
    (∀ u v, |fderiv ℝ (fderiv ℝ (newtonGramDensity hw hwC)) z u v| ≤
      12 * M * d ^ 2 * weakNorm u * weakNorm v) := by
  let A := realMultiplier hw hwC
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have hd : 0 ≤ d := (weakNorm_nonneg z).trans hz
  have hEnergy₀ : 0 ≤ strongFree z := by rw [strongFree_weakNorm]; positivity
  have hEnergy : strongFree z ≤ d ^ 2 := by
    rw [strongFree_weakNorm]
    exact pow_le_pow_left₀ (weakNorm_nonneg _) hz _
  have hA (u : GramPhase) : weakNorm (A u) ≤ M * weakNorm u :=
    symmetric_weakNorm A hM (realMultiplier_norm_le hw hwC) (realMultiplier_symmetric hw hwC) u
  have hPair (u v : GramPhase) {a : ℝ} (ha : weakNorm u ≤ a) :
      |trialWeakPhasePair u v| ≤ 2 * (a * weakNorm v) :=
    (weakPair_abs u v).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha (weakNorm_nonneg _)) (by norm_num))
  have hBasePair (u : GramPhase) := hPair z u hz
  have hWeightedPair (u : GramPhase) :=
    hPair (A z) u ((hA z).trans (mul_le_mul_of_nonneg_left hz hM))
  have hWeight : |gramWeight hw hwC z| ≤ M * d ^ 2 := by
    rw [gramWeight, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    calc
      _ ≤ (2 : ℝ)⁻¹ * (2 * ((M * d) * d)) :=
        mul_le_mul_of_nonneg_left ((hWeightedPair z).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (mul_nonneg hM hd))
            (by norm_num))) (by norm_num)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [newtonGramDensity, abs_mul, abs_of_nonneg hEnergy₀]
    calc
      _ ≤ d ^ 2 * (M * d ^ 2) := by gcongr
      _ = _ := by ring
  · intro u
    simp only [newtonGramDensityGradient, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg hEnergy₀]
    change strongFree z * |trialWeakPhasePair (A z) u| +
      |gramWeight hw hwC z| * |trialWeakPhasePair z u| ≤ _
    calc
      _ ≤ d ^ 2 * (2 * (M * d * weakNorm u)) +
          (M * d ^ 2) * (2 * (d * weakNorm u)) :=
        add_le_add (mul_le_mul hEnergy (hWeightedPair u) (abs_nonneg _) (sq_nonneg _))
          (mul_le_mul hWeight (hBasePair u) (abs_nonneg _) (mul_nonneg hM (sq_nonneg _)))
      _ = _ := by ring
  · intro u v
    have hu := weakNorm_nonneg u
    have hv := weakNorm_nonneg v
    have hWeightedDirections := hPair (A u) v (hA u)
    have hDirections := weakPair_abs u v
    rw [newtonGramDensity_hessian]
    refine (abs_add_four _ _ _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg hEnergy₀]
    change strongFree z * |trialWeakPhasePair (A u) v| +
      |trialWeakPhasePair z u| * |trialWeakPhasePair (A z) v| +
      |trialWeakPhasePair (A z) u| * |trialWeakPhasePair z v| +
      |gramWeight hw hwC z| * |trialWeakPhasePair u v| ≤ _
    calc
      _ ≤ d ^ 2 * (2 * (M * weakNorm u * weakNorm v)) +
          (2 * (d * weakNorm u)) * (2 * (M * d * weakNorm v)) +
          (2 * (M * d * weakNorm u)) * (2 * (d * weakNorm v)) +
          (M * d ^ 2) * (2 * (weakNorm u * weakNorm v)) :=
        add_le_add (add_le_add
          (add_le_add (mul_le_mul hEnergy hWeightedDirections (abs_nonneg _) (sq_nonneg _))
            (mul_le_mul (hBasePair u) (hWeightedPair v) (abs_nonneg _) (by positivity)))
          (mul_le_mul (hWeightedPair u) (hBasePair v) (abs_nonneg _) (by positivity)))
          (mul_le_mul hWeight hDirections (abs_nonneg _) (mul_nonneg hM (sq_nonneg _)))
      _ = _ := by ring

/-- The weighted Gram and its Hessian are controlled by a weak ball. The constant
is uniform in the scale, tapers, weight and strong phase. -/
theorem high_gram_weak :
    ∃ C : ℝ, 0 < C ∧ ∀ {θ θ' : Space3 → ℝ} {A R : ℝ}
      (T : TrialEinsteinCenterOperators trialPositionBump θ θ' A R),
      1 ≤ A → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
        {d : ℝ} (z : GramPhase), weakNorm z ≤ d →
        |newtonCenterGram T hw hwC z| ≤ C * M * d ^ 6 ∧
        ∀ u v, |fderiv ℝ (fderiv ℝ (newtonCenterGram T hw hwC)) z u v| ≤
          C * M * d ^ 4 * weakNorm u * weakNorm v := by
  have hη := trialPositionBump_contDiff 2
  obtain ⟨_, _, hInstalled⟩ :=
    trialEinsteinInstalledLocalizer_bounds hη positionBump_compactSupport positionBump_abs_le_one
  refine ⟨30, by norm_num, ?_⟩
  intro θ θ' A R T hA hθ hθ₁ hθR hθ' hθ'₁ w M hw hwC d z hzd
  obtain ⟨_, hLoc⟩ := hInstalled T hA hθ hθ₁ hθR hθ' hθ'₁
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have hz := weakNorm_nonneg z
  have hd : 0 ≤ d := hz.trans hzd
  have hWeak (b : Space3) (u : GramPhase) : weakNorm (T.localize b u) ≤ weakNorm u :=
    (hLoc b).2.2 u
  have hDensity (b : Space3) :=
    gramDensity_weak hw hwC (T.localize b z) ((hWeak b z).trans hzd)
  have hDeriv (b : Space3) (u : GramPhase) :
      |trialWeakPhasePair (newtonGramDensityGradient hw hwC (T.localize b z)) (T.localize b u)| ≤
        4 * M * d ^ 3 * weakNorm u :=
    ((hDensity b).2.1 (T.localize b u)).trans
      (mul_le_mul_of_nonneg_left (hWeak b u) (by positivity))
  have hHess (b : Space3) (u v : GramPhase) :
      |fderiv ℝ (fderiv ℝ (newtonGramDensity hw hwC))
        (T.localize b z) (T.localize b u) (T.localize b v)| ≤
        12 * M * d ^ 2 * weakNorm u * weakNorm v := by
    refine ((hDensity b).2.2 (T.localize b u) (T.localize b v)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hWeak b u) (by positivity))
      (hWeak b v) (weakNorm_nonneg _) (mul_nonneg (by positivity) (weakNorm_nonneg u))
  let waveProd (u v : GramPhase) (b : Space3) := ‖T.wave b u‖ * ‖T.wave b v‖
  have hWave (u v : GramPhase) : Integrable (waveProd u v) ∧
      (∫ b, waveProd u v b) ≤ weakNorm u * weakNorm v :=
    trialEinsteinTaperedPosition_pair T hθ (taper_abs hθ₁) hθR u v
  have hPair (b : Space3) (u v : GramPhase) :
      |2 * ⟪T.wave b u, T.wave b v⟫_ℝ| ≤ 2 * waveProd u v b := by
    rw [← centerPair_apply]
    exact centerPair_abs _ _ _
  constructor
  · change |∫ b, newtonCenterGramIntegrand T hw hwC z b| ≤ _
    let V := M * d ^ 4
    have hV : 0 ≤ V := by dsimp only [V]; positivity
    calc
      _ ≤ ∫ b, V * waveProd z z b := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((hWave z z).1.const_mul V) (.of_forall fun b => ?_)
        rw [newtonCenterGramIntegrand, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        simpa only [waveProd, pow_two, mul_comm V] using
          mul_le_mul_of_nonneg_left (hDensity b).1 (sq_nonneg ‖T.wave b z‖)
      _ = V * (∫ b, waveProd z z b) := integral_const_mul _ _
      _ ≤ V * (d * d) := mul_le_mul_of_nonneg_left
        ((hWave z z).2.trans (mul_le_mul hzd hzd hz hd)) hV
      _ = M * d ^ 6 := by dsimp only [V]; ring
      _ ≤ 30 * M * d ^ 6 := by
        have hCost : 0 ≤ M * d ^ 6 := by positivity
        linarith
  intro u v
  have hu := weakNorm_nonneg u
  have hv := weakNorm_nonneg v
  rw [(newtonCenterGram_fderiv_integrals T hw hwC hη positionBump_compactSupport
    positionBump_abs_le_one hA hθ hθ₁ hθR hθ' hθ'₁ z u v).2]
  let a₁ := 12 * M * d ^ 2 * weakNorm u * weakNorm v
  let a₂ := 2 * (4 * M * d ^ 3 * weakNorm v)
  let a₃ := 2 * (M * d ^ 4)
  let a₄ := 2 * (4 * M * d ^ 3 * weakNorm u)
  let f₁ (b : Space3) := a₁ * waveProd z z b
  let f₂ (b : Space3) := a₂ * waveProd z u b
  let f₃ (b : Space3) := a₃ * waveProd u v b
  let f₄ (b : Space3) := a₄ * waveProd z v b
  have hI₁ : Integrable f₁ := (hWave z z).1.const_mul a₁
  have hI₂ : Integrable f₂ := (hWave z u).1.const_mul a₂
  have hI₃ : Integrable f₃ := (hWave u v).1.const_mul a₃
  have hI₄ : Integrable f₄ := (hWave z v).1.const_mul a₄
  have hPoint (b : Space3) :
      ‖newtonCenterGramHessian T hw hwC z b u v‖ ≤ (f₁ + f₂ + f₃ + f₄) b := by
    rw [Real.norm_eq_abs, newtonCenterGramHessian_apply]
    apply (abs_add_four _ _ _ _).trans
    simp only [abs_mul, abs_of_nonneg (sq_nonneg ‖T.wave b z‖)]
    have h₁ := mul_le_mul_of_nonneg_left (hHess b u v) (sq_nonneg ‖T.wave b z‖)
    have h₂ := mul_le_mul (hPair b z u) (hDeriv b v) (abs_nonneg _)
      (by dsimp only [waveProd]; positivity)
    have h₃ := mul_le_mul (hDensity b).1 (hPair b u v) (abs_nonneg _) (by positivity)
    have h₄ := mul_le_mul (hDeriv b u) (hPair b z v) (abs_nonneg _) (by positivity)
    simp only [abs_mul] at h₂ h₃ h₄
    refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq ?_
    simp only [Pi.add_apply, f₁, f₂, f₃, f₄, a₁, a₂, a₃, a₄, waveProd]
    ring
  calc
    _ ≤ ∫ b, (f₁ + f₂ + f₃ + f₄) b := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (((hI₁.add hI₂).add hI₃).add hI₄) (.of_forall hPoint)
    _ = a₁ * (∫ b, waveProd z z b) + a₂ * (∫ b, waveProd z u b) +
        a₃ * (∫ b, waveProd u v b) + a₄ * (∫ b, waveProd z v b) := by
      rw [integral_add' ((hI₁.add hI₂).add hI₃) hI₄, integral_add' (hI₁.add hI₂) hI₃,
        integral_add' hI₁ hI₂]
      simp only [f₁, f₂, f₃, f₄, integral_const_mul]
    _ ≤ a₁ * (d * d) + a₂ * (d * weakNorm u) +
        a₃ * (weakNorm u * weakNorm v) + a₄ * (d * weakNorm v) :=
      add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left ((hWave z z).2.trans
          (mul_le_mul hzd hzd hz hd)) (by dsimp only [a₁]; positivity))
          (mul_le_mul_of_nonneg_left ((hWave z u).2.trans
            (mul_le_mul_of_nonneg_right hzd hu)) (by dsimp only [a₂]; positivity)))
        (mul_le_mul_of_nonneg_left (hWave u v).2 (by dsimp only [a₃]; positivity)))
        (mul_le_mul_of_nonneg_left ((hWave z v).2.trans
          (mul_le_mul_of_nonneg_right hzd hv)) (by dsimp only [a₄]; positivity))
    _ = _ := by dsimp only [a₁, a₂, a₃, a₄]; ring

/-- The degree-six increment representation holds for any installed taper pair
satisfying the same bounds, including the rescaled pair at admissible width. -/
theorem high_gram_increments {θ θ' : Space3 → ℝ} {A R : ℝ}
    (T : TrialEinsteinCenterOperators trialPositionBump θ θ' A R)
    (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M) :
    NewtonIncrements 6 (fun _ => newtonCenterGram T hw hwC) := by
  obtain ⟨C, hC⟩ := newtonCenterGramCoefficient_bounds T hw hwC (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one hA hθ hθ₁ hθR hθ' hθ'₁
  let G := trialCenterIntegrateMultilinear (newtonCenterGramCoefficient T hw hwC)
    (fun u => (hC u).1) C (fun u => (hC u).2)
  refine newton_increments_constant G (funext fun z => ?_)
  exact integral_congr_ae (Eventually.of_forall fun b =>
    (newtonCenterGramCoefficient_diagonal T hw hwC z b).symm)

end QG.Scalar.Fields
