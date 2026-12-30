import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierLongitudinalCoefficientPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialConfigurationPath

/-! Both signed characteristics through an attained phase point. -/

noncomputable section
open Set QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private reachedConfigurationReadout_add from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout
open private evalMode_lifted_line from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialConfigurationPath

set_option maxRecDepth 3500
set_option maxHeartbeats 1750000

/-- The frozen full configuration along a lifted line has the original
longitudinal gradient plus the discarded entrance term. -/
theorem hasDerivAt_reachedConfiguration_liftedLine (s n : ℕ) (Q θ r : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (g₀ : ReducedComponent → CylinderL2)
    (ha : ∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < (∞ : ℝ≥0∞))
    (hu : ∀ j, u (.inr (((2 : Axis).succ),j)) =
      cylinderCut n (g₀ j) + cylinderCutDerivative Q n 2 (u (.inl j))) :
    let y := x + r • axis 2
    let φ := θ + Q * r
    let G j := (cylinderCutReadout n 0 φ y (u (.inr (((2 : Axis).succ),j)))).re
    let R j := (evalMode 0 (phaseModeDerivative Q 2 (sourceDensity s (a j))) φ y).re -
      (cylinderCutReadout n 0 φ y (g₀ j)).re
    HasDerivAt (fun τ => reachedConfigurationReadout s n 0 (θ + Q * τ)
      (x + τ • axis 2) a u) (G + R) r := by
  intro y φ G R
  apply hasDerivAt_pi.mpr
  intro j
  let ψ := θ - Q * x 2
  let f := fun z => reachedConfigurationReadout s n Q ψ z a u j
  have hD : HasDerivAt (fun t : ℝ => f (y + t • axis 2)) (G j + R j) 0 := by
    have h := hasLineDerivAt_reachedConfigurationReadout s n Q ψ y a u 2 j (g₀ j) (ha j) (hu j)
    simpa only [HasLineDerivAt, f, G, R, y, φ, ψ, ← evalMode_lifted_line,
      ← cylinderCutReadout_lifted_longitudinal] using h
  have hIncl : HasDerivAt (fun t : ℝ => t - r) 1 r := (hasDerivAt_id' r).sub_const r
  have h := hD.comp_of_eq r hIncl (by simp)
  have he (t : ℝ) : y + (t - r) • axis 2 = x + t • axis 2 := by
    dsimp only [y]
    rw [add_assoc, ← add_smul, show r + (t - r) = t by ring]
  simpa only [Function.comp_def, mul_one, Pi.add_apply, he, f, reachedConfigurationReadout, ψ,
    evalMode_lifted_line] using h

/-- Bounded reached physical configuration and lifted gradient supply
the two characteristics with either signed endpoint as anchor. -/
theorem exists_reached_spatialCharacteristics :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (s n : ℕ) (Q θ : ℝ) (x : Space3)
      (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState) (g₀ : ReducedComponent → CylinderL2)
      {t : ℝ} {L : NNReal},
    (∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < (∞ : ℝ≥0∞)) →
    ContinuousOn u (uIcc 0 t) →
    (∀ τ ∈ uIcc 0 t, ∀ j, u τ (.inr (((2 : Axis).succ),j)) =
      cylinderCut n (g₀ j) + cylinderCutDerivative Q n 2 (u τ (.inl j))) →
    let z τ φ y := reachedConfigurationReadout s n 0 φ y a (u τ)
    (∀ τ ∈ uIcc 0 t, ∀ φ y, ‖z τ φ y‖ < δ) →
    (∀ τ ∈ uIcc 0 t, ∀ φ y,
      ‖(fun j => (cylinderCutReadout n 0 φ y (u τ (.inr (((2 : Axis).succ),j)))).re +
        ((evalMode 0 (phaseModeDerivative Q 2 (sourceDensity s (a j))) φ y).re -
          (cylinderCutReadout n 0 φ y (g₀ j)).re))‖ ≤ L) →
    ∃ γ : Bool → ℝ → ℝ, (∀ σ, γ σ t = 0) ∧
      ∀ σ τ, τ ∈ uIcc 0 t →
      HasDerivWithinAt (γ σ)
        (-reducedLongitudinalEigenvalue σ (z τ (θ + Q * γ σ τ) (x + γ σ τ • axis 2)))
        (uIcc 0 t) τ := by
  obtain ⟨δ,K,hδ,hK,hPrice⟩ := exists_reducedLongitudinalCoefficient_prices
  refine ⟨δ,hδ,?_⟩
  intro s n Q θ x a u g₀ t L ha hu hCompat z hSmall hLift
  let K₀ : NNReal := ⟨K,hK⟩
  have hDiff σ q (hq : ‖q‖ < δ) : DifferentiableAt ℝ (reducedLongitudinalEigenvalue σ) q := by
    have h := hPrice q hq
    have he : reducedLongitudinalEigenvalue σ =
        (fun v => reducedLongitudinalEigenvalue σ v - reducedLongitudinalVelocityCoeff v) +
          reducedLongitudinalVelocityCoeff := by funext v; exact (sub_add_cancel _ _).symm
    rw [he]
    exact (((h.2.2.1 σ).2.2.differentiableAt (by decide))).add
      ((h.2.2.2.2.2.1).differentiableAt (by decide))
  have hC (r : ℝ) : ContinuousOn (fun τ => z τ (θ + Q * r) (x + r • axis 2)) (uIcc 0 t) := by
    apply continuousOn_pi.mpr
    intro j
    change ContinuousOn (fun τ => reachedConfigurationReadout s n 0 (θ + Q * r) (x+r • axis 2) a (u τ) j) _
    simp only [reachedConfigurationReadout_add]
    exact continuousOn_const.add
      (Complex.continuous_re.comp_continuousOn
        ((cylinderCutReadout n 0 (θ + Q * r) (x + r • axis 2)).continuous.comp_continuousOn
          ((continuous_apply (Sum.inl j)).comp_continuousOn hu)))
  have hPath (σ : Bool) : ∃ γ : ℝ → ℝ, γ t = 0 ∧ ∀ τ ∈ uIcc 0 t,
      HasDerivWithinAt γ
        (-reducedLongitudinalEigenvalue σ (z τ (θ + Q * γ τ) (x + γ τ • axis 2)))
        (uIcc 0 t) τ := by
    apply exists_reducedLongitudinalCharacteristic σ z Q θ x
      (l := min 0 t) (r := max 0 t) (L := K₀) (K := K₀ * L) right_mem_uIcc
    · intro τ hτ
      let F r := z τ (θ + Q * r) (x + r • axis 2)
      have hD r := hasDerivAt_reachedConfiguration_liftedLine s n Q θ r x a (u τ) g₀ ha (hCompat τ hτ)
      have hLine r := (hDiff σ (F r) (hSmall τ hτ _ _)).hasFDerivAt.comp_hasDerivAt r (hD r)
      apply lipschitzWith_of_nnnorm_deriv_le (fun r => (hLine r).differentiableAt)
      intro r
      rw [(hLine r).deriv]
      change ‖fderiv ℝ (reducedLongitudinalEigenvalue σ) (F r) _‖ ≤ K * (L : ℝ)
      exact ((fderiv ℝ (reducedLongitudinalEigenvalue σ) (F r)).le_opNorm _).trans
        (mul_le_mul ((hPrice (F r) (hSmall τ hτ _ _)).2.1 σ).2 (hLift τ hτ _ _) (norm_nonneg _) hK)
    · intro r τ hτ
      have hc : ContinuousAt (reducedLongitudinalEigenvalue σ) (z τ (θ + Q * r) (x + r • axis 2)) :=
        (hDiff σ _ (hSmall τ hτ _ _)).continuousAt
      exact hc.comp_continuousWithinAt (f := fun q => z q (θ + Q * r) (x + r • axis 2)) (hC r τ hτ)
    · intro τ hτ r
      exact ((hPrice _ (hSmall τ hτ _ _)).2.1 σ).1
  choose γ hγ hDeriv using hPath
  exact ⟨γ,hγ,hDeriv⟩

end QG.Scalar.Geometry.AuxiliaryPrice
