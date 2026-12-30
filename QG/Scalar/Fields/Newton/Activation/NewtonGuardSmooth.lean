import QG.Scalar.Fields.Newton.Activation.NewtonActivationLeg
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

/-! The scalar activation has a smooth extension to all additive coordinates. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open private softLambda softGamma softAngle softDenominator softDenominator_spec
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private strongProfile_range from QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard

set_option autoImplicit false

private def newtonGuardDenominator (a v : ℝ) : ℝ :=
  v * Real.smoothTransition (64 * v / a + 2) +
    (a / 16) * (1 - Real.smoothTransition (16 * v / a - 1))

private theorem newtonGuardDenominator_eq {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    newtonGuardDenominator a v = softDenominator a v := by
  have hArg : 1 ≤ 64 * v / a + 2 := by
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hv) ha.le]
  rw [newtonGuardDenominator, Real.smoothTransition.one_of_one_le hArg, mul_one, softDenominator]

private theorem newtonGuardDenominator_lower {a : ℝ} (ha : 0 < a) (v : ℝ) :
    a / 32 ≤ newtonGuardDenominator a v := by
  by_cases hv : 0 ≤ v
  · rw [newtonGuardDenominator_eq ha hv]
    exact (le_max_right _ _).trans (softDenominator_spec ha hv).1
  have hv' : v ≤ 0 := (lt_of_not_ge hv).le
  have hFloor : 16 * v / a - 1 ≤ 0 := by
    linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : 16 * v ≤ 0) ha.le]
  rw [newtonGuardDenominator, Real.smoothTransition.zero_of_nonpos hFloor, sub_zero, mul_one]
  by_cases hlo : v ≤ -(a / 32)
  · have hCut : 64 * v / a + 2 ≤ 0 := by
      have hDiv : 64 * v / a ≤ -2 := (div_le_iff₀ ha).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hCut, mul_zero, zero_add]
    linarith
  · have hTerm : v ≤ v * Real.smoothTransition (64 * v / a + 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one _) hv'
    linarith

/-- Use the same activation factors with a denominator that stays positive
on the ambient seven-dimensional space when the scale is positive. -/
def newtonGuardSymbol (a ε : ℝ) (p : Fin 7 → ℝ) : ℝ :=
  movingOrderedWait_strongProfile (p 0 / a) * softLambda a (p 1) *
    softGamma ((p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2)) / ε) *
    Real.sin (softAngle (p 3 / newtonGuardDenominator a (p 2)))

theorem newtonGuardSymbol_eq_activation {a ε : ℝ} (ha : 0 < a) (p : Fin 7 → ℝ)
    (hp : 0 ≤ p 2) : newtonGuardSymbol a ε p = newtonActivationSymbol a ε p := by
  rw [newtonGuardSymbol, newtonActivationSymbol, newtonGuardDenominator_eq ha hp]

theorem newtonGuardSymbol_smooth {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    ContDiff ℝ ∞ (newtonGuardSymbol a ε) := by
  have hTransition : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hDen : ContDiff ℝ ∞ (newtonGuardDenominator a) := by
    unfold newtonGuardDenominator
    have hCut : ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition (64 * v / a + 2)) :=
      hTransition.comp (by fun_prop)
    have hFloor : ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition (16 * v / a - 1)) :=
      hTransition.comp (by fun_prop)
    exact (contDiff_id.mul hCut).add (contDiff_const.mul (contDiff_const.sub hFloor))
  have hStrong : ContDiff ℝ ∞ (fun p : Fin 7 → ℝ => movingOrderedWait_strongProfile (p 0 / a)) := by
    unfold movingOrderedWait_strongProfile
    exact contDiff_const.sub (hTransition.comp (by fun_prop))
  have hLambda : ContDiff ℝ ∞ (fun p : Fin 7 → ℝ => softLambda a (p 1)) := by
    unfold softLambda
    exact hTransition.comp (by fun_prop)
  have hGamma : ContDiff ℝ ∞ (fun p : Fin 7 → ℝ =>
      softGamma ((p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2)) / ε)) := by
    unfold softGamma
    exact hTransition.comp (by fun_prop)
  have hRatio : ContDiff ℝ ∞ (fun p : Fin 7 → ℝ => p 3 / newtonGuardDenominator a (p 2)) :=
    (contDiff_apply ℝ ℝ (3 : Fin 7)).div (hDen.comp (contDiff_apply ℝ ℝ (2 : Fin 7)))
      (fun p => ((by positivity : 0 < a / 32).trans_le (newtonGuardDenominator_lower ha (p 2))).ne')
  have hAngle : ContDiff ℝ ∞ (fun p : Fin 7 → ℝ => softAngle (p 3 / newtonGuardDenominator a (p 2))) := by
    unfold softAngle
    exact contDiff_const.mul (hTransition.comp ((contDiff_const.mul hRatio).sub contDiff_const))
  exact ((hStrong.mul hLambda).mul hGamma).mul (Real.contDiff_sin.comp hAngle)

theorem abs_newtonGuardSymbol_le (a ε : ℝ) (p : Fin 7 → ℝ) :
    |newtonGuardSymbol a ε p| ≤ 1 := by
  have hTransition (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  have hStrong (t : ℝ) : |movingOrderedWait_strongProfile t| ≤ 1 := by
    rw [abs_of_nonneg (strongProfile_range t).1]
    exact (strongProfile_range t).2
  simp only [newtonGuardSymbol, abs_mul]
  calc
    _ ≤ ((1 : ℝ) * 1 * 1) * 1 := by
      gcongr
      · exact hStrong _
      · exact hTransition _
      · exact hTransition _
      · exact Real.abs_sin_le_one _
    _ = _ := by norm_num

end QG.Scalar.Fields
