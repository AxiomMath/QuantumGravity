import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicPath

/-! The full configuration along a signed characteristic, including the
uncut entrance term. -/

noncomputable section
open QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private reachedConfigurationReadout_add from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private theorem evalMode_lifted_line (f : ModeDensity) (Q θ r : ℝ) (x : Space3) :
    evalMode 0 f (θ + Q * r) (x + r • axis 2) =
      evalMode Q f (θ - Q * x 2) (x + r • axis 2) := by
  let y := x + r • axis 2
  have hy : y 2 = x 2 + r := by simp [y, PiLp.add_apply, PiLp.smul_apply, axis]
  have hPhase : θ + Q * r + 0 * y 2 - Q * y 2 = θ - Q * x 2 := by rw [hy]; ring
  exact (evalMode_change_carrier Q 0 (θ + Q * r) y f).symm.trans
    (congrArg (fun t => evalMode Q f t y) hPhase)

/-- The true configuration along a lifted curve has the cut velocity
plus the curve speed times the longitudinal gradient and its entrance
tail. The formula holds on signed closed intervals. -/
theorem hasDerivWithinAt_reachedConfiguration_liftedPath (s n : ℕ) (Q θ : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    (g₀ : ReducedComponent → CylinderL2) {γ : ℝ → ℝ} {γ' t : ℝ} {J : Set ℝ}
    (ha : ∀ j, modeSourceNorm 1 1 (sourceDensity s (a j)) < (∞ : ℝ≥0∞))
    (hTime : ∀ j, HasDerivWithinAt (fun τ => u τ (.inl j)) (u t (.inr (0,j))) J t)
    (hSpace : ∀ j, u t (.inr (((2 : Axis).succ),j)) =
      cylinderCut n (g₀ j) + cylinderCutDerivative Q n 2 (u t (.inl j)))
    (hγ : HasDerivWithinAt γ γ' J t) :
    let y := x + γ t • axis 2
    let φ := θ + Q * γ t
    let V j := (cylinderCutReadout n 0 φ y (u t (.inr (0,j)))).re
    let G j := (cylinderCutReadout n 0 φ y (u t (.inr (((2 : Axis).succ),j)))).re
    let R j := (evalMode 0 (phaseModeDerivative Q 2 (sourceDensity s (a j))) φ y).re -
      (cylinderCutReadout n 0 φ y (g₀ j)).re
    HasDerivWithinAt (fun τ => reachedConfigurationReadout s n 0 (θ + Q * γ τ)
      (x + γ τ • axis 2) a (u τ)) (V + γ' • (G + R)) J t := by
  intro y φ V G R
  apply hasDerivWithinAt_pi.mpr
  intro j
  let f := sourceDensity s (a j)
  let ψ := θ - Q * x 2
  have hf := sourceDensity_measurable s (a j)
  have hI := phaseFrequencyIntegrable_of_modeNorm hf (ha j)
  have hM := phaseFrequency_firstMoment Q hf (ha j)
  have hFt := ((contDiff_one_evalMode Q ψ hf hI hM).differentiable one_ne_zero y).hasFDerivAt
  have hY : HasDerivWithinAt (fun r => x + γ r • axis 2) (γ' • axis 2) J t :=
    (hγ.smul_const _).const_add x
  have hA := (Complex.reCLM.hasFDerivAt.comp y hFt).comp_hasDerivWithinAt t hY
  simp only [ContinuousLinearMap.comp_apply, map_smul, Complex.reCLM_apply,
    fderiv_evalMode_apply_axis Q ψ y 2 hf hI hM, smul_eq_mul] at hA
  have hTail : HasDerivWithinAt (fun r => (evalMode 0 f (θ + Q * γ r) (x + γ r • axis 2)).re)
      (γ' * (evalMode 0 (phaseModeDerivative Q 2 f) φ y).re) J t := by
    simpa only [Function.comp_def, Complex.reCLM_apply, evalMode_lifted_line, ψ, y, φ, f] using hA
  have hMain := hasDerivWithinAt_cylinderCutReadout_lifted_longitudinal n Q θ x (hTime j) hγ
  have hCut : cylinderCutReadout n 0 φ y (cylinderCut n (g₀ j)) =
      cylinderCutReadout n 0 φ y (g₀ j) := by simp only [cylinderCutReadout_apply,cylinderCut_idem]
  simp only [reachedConfigurationReadout_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply (hTail.add hMain).congr_deriv
  change γ' * (evalMode 0 (phaseModeDerivative Q 2 f) φ y).re +
    (V j + γ' * (cylinderCutReadout n 0 φ y (cylinderCutDerivative Q n 2 (u t (.inl j)))).re) =
      V j + γ' * (G j + R j)
  simp only [G,R,f,hSpace j,map_add,Complex.add_re,hCut]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
