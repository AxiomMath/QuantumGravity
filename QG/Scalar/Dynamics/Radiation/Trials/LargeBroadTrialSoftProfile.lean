import QG.Scalar.Fields.Newton.Activation.NewtonGuardSmooth
import QG.Scalar.Geometry.Dirichlet.FreeProjection

/-! Smoothness of the two soft angular profiles along the trial coordinates. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Geometry.Dirichlet
open private softLambda softAngle softGamma softDenominator
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private newtonGuardDenominator newtonGuardDenominator_eq newtonGuardDenominator_lower
  from QG.Scalar.Fields.Newton.Activation.NewtonGuardSmooth

set_option autoImplicit false

private abbrev E := ↥freeSpace

theorem broad_trial_soft_profile {a ε : ℝ} (ha : 0 < a)
    {p : E → Fin 7 → ℝ} (hp : ∀ i, ContDiff ℝ ∞ (fun z => p z i))
    (hpos : ∀ z, 0 ≤ p z 2) :
    ContDiff ℝ ∞ (fun z =>
      (softLambda a (p z 1) * Real.sin (softAngle (p z 3 / softDenominator a (p z 2)))) ^ 2) ∧
    ContDiff ℝ ∞ (fun z =>
      softGamma (((p z 2)^2 - ((p z 4)^2 + (p z 5)^2 + (p z 6)^2)) / ε) ^ 2 - 1) := by
  have hTransition : ContDiff ℝ ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff
  constructor
  · have hDen : ContDiff ℝ ∞ (newtonGuardDenominator a) := by
      have hCut : ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition (64 * v / a + 2)) :=
        hTransition.comp (by fun_prop)
      have hFloor : ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition (16 * v / a - 1)) :=
        hTransition.comp (by fun_prop)
      unfold newtonGuardDenominator
      exact (contDiff_id.mul hCut).add (contDiff_const.mul (contDiff_const.sub hFloor))
    have hDenEq : (fun z => newtonGuardDenominator a (p z 2)) =
        fun z => softDenominator a (p z 2) :=
      funext fun z => newtonGuardDenominator_eq ha (hpos z)
    have hPhysical : ContDiff ℝ ∞ (fun z => softDenominator a (p z 2)) := by
      rw [← hDenEq]
      exact hDen.comp (hp 2)
    have hNonzero (z : E) : softDenominator a (p z 2) ≠ 0 := by
      rw [← newtonGuardDenominator_eq ha (hpos z)]
      exact ((by positivity : 0 < a / 32).trans_le (newtonGuardDenominator_lower ha (p z 2))).ne'
    have hRatio : ContDiff ℝ ∞ (fun z => p z 3 / softDenominator a (p z 2)) := by
      exact (hp 3).div hPhysical hNonzero
    have hAngle : ContDiff ℝ ∞ (fun z => softAngle (p z 3 / softDenominator a (p z 2))) := by
      unfold softAngle
      exact contDiff_const.mul (hTransition.comp ((contDiff_const.mul hRatio).sub contDiff_const))
    have hLambda : ContDiff ℝ ∞ (fun z => softLambda a (p z 1)) := by
      unfold softLambda
      simp only [div_eq_mul_inv]
      exact hTransition.comp (((contDiff_const.mul (hp 1)).mul contDiff_const).sub contDiff_const)
    exact (hLambda.mul (Real.contDiff_sin.comp hAngle)).pow 2
  · let g (z : E) := ((p z 2)^2 - ((p z 4)^2 + (p z 5)^2 + (p z 6)^2)) / ε
    have hInput : ContDiff ℝ ∞ g := by
      simp only [g, div_eq_mul_inv]
      exact (((hp 2).pow 2).sub ((((hp 4).pow 2).add ((hp 5).pow 2)).add ((hp 6).pow 2))).mul contDiff_const
    have hGamma : ContDiff ℝ ∞ (fun z => softGamma (g z)) := by
      unfold softGamma
      simp only [div_eq_mul_inv]
      exact hTransition.comp ((hInput.mul contDiff_const).sub contDiff_const)
    exact (hGamma.pow 2).sub contDiff_const

end QG.Scalar.Dynamics.Radiation
