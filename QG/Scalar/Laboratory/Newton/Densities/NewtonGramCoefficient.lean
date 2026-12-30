import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterGram
import QG.Scalar.Laboratory.Newton.Densities.NewtonGramDensity

/-! The degree-six coefficient of the weighted removal Gram. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private realMultiplier from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private gramDensity gramDensity_norm from QG.Scalar.Laboratory.Newton.Densities.NewtonCenterGram
open private prepend prepend_apply energyPair energyPair_diagonal
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficients
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private coefficient_integrability centerHalfPair_continuous
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficientBounds
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private diagonal from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialCenterMultilinear

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev GramPhase := ↥freeSpace

private local instance : NormedAddCommGroup (GramPhase →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (GramPhase →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

variable {η θ θ' : Space3 → ℝ} {A R : ℝ} (L : TrialEinsteinCenterOperators η θ θ' A R)
    {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)

def newtonCenterGramIntegrand (x : GramPhase) (b : Space3) : ℝ :=
  ‖L.wave b x‖ ^ 2 * newtonGramDensity hw hwC (L.localize b x)

/-- Two wave slots and four localized slots for the actual weighted Gram. -/
def newtonCenterGramCoefficient (b : Space3) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 6 => GramPhase) ℝ :=
  prepend ((2 : ℝ)⁻¹ • centerPair (L.wave b))
    (gramDensity (L.localize b) (energyPair.comp (realMultiplier hw hwC)))

theorem newtonCenterGramCoefficient_diagonal (x : GramPhase) (b : Space3) :
    diagonal (newtonCenterGramCoefficient L hw hwC b) x = newtonCenterGramIntegrand L hw hwC x b := by
  have hWave : ((2 : ℝ)⁻¹ • centerPair (L.wave b)) x x = ‖L.wave b x‖ ^ 2 := by
    simp only [smul_apply, smul_eq_mul]
    rw [centerPair_apply, real_inner_self_eq_norm_sq]
    ring
  simp only [diagonal, newtonCenterGramCoefficient, gramDensity, prepend_apply, Fin.tail_def,
    ContinuousLinearMap.bilinearComp_apply, ContinuousMultilinearMap.uncurry0_apply, mul_one]
  rw [hWave, energyPair_diagonal]
  rfl

/-- Every fixed argument tuple has an integrable scalar coefficient and
one common integral bound in the strong product norm. -/
theorem newtonCenterGramCoefficient_bounds
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1)
    (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Set.Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Set.Icc 0 1) :
    ∃ C : ℝ, ∀ u,
      Integrable (fun b => newtonCenterGramCoefficient L hw hwC b u) ∧
        |∫ b, newtonCenterGramCoefficient L hw hwC b u| ≤ C * ∏ i, ‖u i‖ := by
  obtain ⟨K, _, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨_, hLoc⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  have hWave (u v : GramPhase) := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR u v
  let D := ‖weakHilbert‖ ^ 2
  have hWaveB (u v : GramPhase) : (∫ b, ‖L.wave b u‖ * ‖L.wave b v‖) ≤ D * ‖u‖ * ‖v‖ := by
    refine (hWave u v).2.trans ?_
    exact (mul_le_mul (weakHilbert.le_opNorm u) (weakHilbert.le_opNorm v)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [D]; ring)
  let P := energyPair.comp (realMultiplier hw hwC)
  let cap := (‖energyPair‖ * K ^ 2) * (‖P‖ * K ^ 2)
  let Q (b : Space3) := gramDensity (L.localize b) P
  have hU := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR
  have hK := trialEinsteinInstalledLocalizer_continuous L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  have hPair (B : GramPhase →L[ℝ] GramPhase →L[ℝ] ℝ) (u v : GramPhase) :
      Continuous (fun b => B (L.localize b u) (L.localize b v)) :=
    (B.continuous.comp (hK u)).clm_apply (hK v)
  refine ⟨cap * D, fun u => ?_⟩
  exact coefficient_integrability L Q (C := cap) (fun b => gramDensity_norm P (hLoc b).1)
    (fun x y => (hWave x y).1) hWaveB u (by
      apply Continuous.aestronglyMeasurable
      simp only [Q, gramDensity, prepend_apply, ContinuousLinearMap.bilinearComp_apply,
        ContinuousMultilinearMap.uncurry0_apply, mul_one]
      exact (centerHalfPair_continuous L hU _ _).mul ((hPair energyPair _ _).mul (hPair P _ _)))

end QG.Scalar.Laboratory
