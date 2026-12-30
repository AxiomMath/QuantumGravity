import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrements
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian

/-! Homogeneous increments of the physical lower-edge Hamiltonian.
The initial term is exactly the degree-six bias. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private diagonal from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialCenterMultilinear
open private prepend_apply densityTerm biasTerm phaseTaylorCoeff
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficients
open private densityTerm_norm biasTerm_norm coefficient_integrability
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficientBounds
open private remainder_normalized from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

variable {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R) (c : Constants) (β : ℝ)

private theorem term_zero (x : E) (b : Space3) (n : ℕ) (hn : n < 3) :
    diagonal (trialEinsteinCenterTerm L c n b) x = 0 := by
  simp only [diagonal, trialEinsteinCenterTerm, densityTerm, prepend_apply, Fin.tail_def,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, phaseTaylorCoeff, smul_apply,
    remainder_normalized c _ n hn, smul_zero, mul_zero]

private theorem center_increments
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ b, |η b| ≤ 1)
    (hA : 1 ≤ A) (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Set.Icc 0 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Set.Icc 0 1) :
    NewtonIncrements 6 (fun n => trialEinsteinCenterMass L c n β) := by
  obtain ⟨_, _, installed⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨_, hK⟩ := installed L hA hθ hθ₁ hθR hθ' hθ'₁
  have wave (v w : E) := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR v w
  have bound (v w : E) : (∫ b, ‖L.wave b v‖ * ‖L.wave b w‖) ≤
      ‖weakHilbert‖ ^ 2 * ‖v‖ * ‖w‖ := by
    refine (wave v w).2.trans ?_
    exact (mul_le_mul (weakHilbert.le_opNorm v) (weakHilbert.le_opNorm w)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hU := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR
  have hLoc := trialEinsteinInstalledLocalizer_continuous L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  have main (n : ℕ) (u : Fin (n+4) → E) :=
    coefficient_integrability L (fun b => densityTerm c (L.localize b) n)
      (fun b => densityTerm_norm c (hK b).1 n) (fun v w => (wave v w).1) bound u
      (trialEinsteinCenterTerm_continuous L c hU hLoc n u).aestronglyMeasurable
  have bias (u : Fin 6 → E) :=
    coefficient_integrability L (fun b => biasTerm (L.localize b) β)
      (fun b => biasTerm_norm (hK b).1 β) (fun v w => (wave v w).1) bound u
      (trialEinsteinCenterBias_continuous L hU hLoc β u).aestronglyMeasurable
  let T (n : ℕ) := trialCenterIntegrateMultilinear (trialEinsteinCenterTerm L c n)
    (fun u => (main n u).1) _ (fun u => (main n u).2)
  let B := trialCenterIntegrateMultilinear (trialEinsteinCenterBias L β)
    (fun u => (bias u).1) _ (fun u => (bias u).2)
  have formula (N : ℕ) (x : E) : trialEinsteinCenterMass L c N β x =
      (∑ n ∈ Finset.range (N+3), diagonal (T n) x) + diagonal B x := by
    have hi (n : ℕ) : Integrable (fun b => diagonal (trialEinsteinCenterTerm L c n b) x) :=
      (main n (fun _ => x)).1
    have hb : Integrable (fun b => diagonal (trialEinsteinCenterBias L β b) x) :=
      (bias (fun _ => x)).1
    unfold trialEinsteinCenterMass
    simp_rw [trialEinsteinCenterIntegrand_coefficients]
    rw [integral_add (integrable_finsetSum _ (fun n _ => hi n)) hb,
      integral_finsetSum _ (fun n _ => hi n)]
    rfl
  rintro (_ | n)
  · refine ⟨B,funext fun x => ?_⟩
    rw [newtonIncrement, formula, Finset.sum_eq_zero,zero_add]
    · rfl
    intro n hn
    change (∫ b, diagonal (trialEinsteinCenterTerm L c n b) x) = 0
    simp_rw [term_zero L c x _ n (Finset.mem_range.mp hn), integral_zero]
  · refine ⟨T (n+3), funext fun x => ?_⟩
    rw [newtonIncrement, Pi.sub_apply, formula, formula, show n+1+3 = n+3+1 by omega,
      Finset.sum_range_succ, add_sub_add_right_eq_sub, add_sub_cancel_left]
    rfl

/-- Each increase in the retained degree inserts exactly one integrated
multilinear diagonal at this edge. The degree index for the initial
mass is six because the uncorrected low Taylor coefficients vanish. -/
theorem newton_mass_increments (c : Constants) (F : Profiles) (j : ℕ)
    (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ₁ : 1 ≤ ℓ) (β : ℝ) :
    let K := newtonEdgeOperators c F j hj hq ℓ hℓ
    NewtonIncrements 6 (fun n => trialEinsteinCenterMass K c n β) := by
  intro K
  exact center_increments K c β (trialPositionBump_contDiff 2) positionBump_compactSupport
    positionBump_abs_le_one hℓ₁ (edgeTaper_measurable c F j)
    (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)) (edgeTaper_zero c F j hj hq)
    (edgePrimeTaper_measurable c j) (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))

end QG.Scalar.Laboratory
