import QG.Scalar.Fields.Operators.MarkedWaitMovingFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-! The scalar phase and the centred residual in the Newton moving frame. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The physical scalar and the Weyl phase rates have a common primitive
normalized at the opening. -/
theorem newton_moving_phase (L : ℝ) (c : Constants) (d : ℝ → ℝ) (f g : ℝ → Amp)
    (hd : Continuous d) (hPair : Continuous (fun s => (pairAmp (f s) (g s)).im)) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ∀ s,
      HasDerivAt θ (-(L ^ 2 * d s / c.hbar) - (pairAmp (f s) (g s)).im) s := by
  let rate (s : ℝ) := -(L ^ 2 * d s / c.hbar) - (pairAmp (f s) (g s)).im
  have hRate : Continuous rate :=
    ((continuous_const.mul hd).div_const c.hbar).neg.sub hPair
  refine ⟨fun s => ∫ t in (0 : ℝ)..s, rate t, by simp, fun s => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right (hRate.intervalIntegrable _ _)
    hRate.aestronglyMeasurable.stronglyMeasurableAtFilter hRate.continuousAt

/-- The chosen phase cancels the Weyl scalar and centres the physical energy
in the norm used by the moving-frame estimate. -/
theorem newton_moving_cancellation (H : Hilbert) (c : Constants) {L : ℝ} (_hL : 0 < L)
    (d b : ℝ) (v v' y a : H.E) :
    ‖v' + Complex.I • (y + b • v) +
      (Complex.I * (↑(-(L ^ 2 * d / c.hbar) - b) : ℂ)) • v +
      (Complex.I * (L / c.hbar : ℝ)) • a‖ =
    ‖v' + (Complex.I * ((c.hbar⁻¹ : ℝ) : ℂ)) • (L • (a - (L * d) • v) + c.hbar • y)‖ := by
  apply congrArg norm
  simp only [← Complex.coe_smul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
  have hc : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
  match_scalars <;> field_simp [hc]
  ring

end QG.Scalar.Fields
