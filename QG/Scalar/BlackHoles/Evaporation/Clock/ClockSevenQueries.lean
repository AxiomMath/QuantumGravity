import QG.Scalar.BlackHoles.Evaporation.Clock.ClockInverseBudget

/-! The seven queries for the same clock draw. Each inverse uses its
prescribed forward comparison, with a separate calibration error when
the label is extracted in the last old cell. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Evaporation.ClockSevenQueries

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure QG.ScalarModel.Mat3}
  {fibre : ClockTest → QG.ScalarModel.Hilbert}

/-- The inverse test identifies the actual input and the ideal outgoing
column with those from its assigned forward query. Its own read is
contractive and takes the applied adjoint before the final label cut. -/
structure AppliedComparison (D : ClockTests Ω μ fibre) (forward inverse : ClockTest) where
  input : QG.ScalarModel.Hilbert
  isometry : Ω → input.E →ₗᵢ[ℂ] Lp (fibre forward).E 2
    (QG.Canonical.BH.IdleLaw.terminalMeasure μ)
  incident : Ω → input.E
  read : Ω → input.E →L[ℂ] Lp (fibre inverse).E 2
    (QG.Canonical.BH.IdleLaw.terminalMeasure μ)
  contractive : ∀ U, ‖read U‖ ≤ 1
  forward_column : ∀ U, D.actual forward U = isometry U (incident U)
  inverse_column : ∀ U, D.actual inverse U =
    read U ((isometry U).toContinuousLinearMap.adjoint (D.ideal forward U))

namespace AppliedComparison

variable {D : ClockTests Ω μ fibre} {forward inverse : ClockTest}

theorem norm_le (C : AppliedComparison D forward inverse) (U : Ω) :
    ‖D.actual inverse U - D.ideal inverse U‖ ≤
      ‖D.actual forward U - D.ideal forward U‖ + ‖C.read U (C.incident U) - D.ideal inverse U‖ := by
  rw [C.forward_column, C.inverse_column]
  exact ClockTests.calibratedInverse_le (C.isometry U) (C.read U) (C.contractive U) _ _ _

/-- This is a bound on the whole original Haar integral. Its
calibration cost is paid once on the same mixer sample. -/
theorem loss_le (C : AppliedComparison D forward inverse) (ν : Measure Ω)
    {g : Ω → ℝ}
    (hg : ∀ᵐ U ∂ν, ‖C.read U (C.incident U) - D.ideal inverse U‖ ≤ g U) :
    (∫⁻ U, ENNReal.ofReal (D.loss inverse U) ∂ν) ≤
      2 * (∫⁻ U, ENNReal.ofReal (D.loss forward U) ∂ν) +
        2 * (∫⁻ U, ENNReal.ofReal (g U ^ 2) ∂ν) := by
  let f (U : Ω) := ENNReal.ofReal (D.loss forward U)
  let c (U : Ω) := ENNReal.ofReal (g U ^ 2)
  have hf : Measurable f := ENNReal.continuous_ofReal.measurable.comp (D.measurable_loss forward)
  have hsplit : (∫⁻ U, 2 * f U + 2 * c U ∂ν) =
      2 * (∫⁻ U, f U ∂ν) + 2 * (∫⁻ U, c U ∂ν) := by
    rw [lintegral_add_left (show Measurable (fun U => 2 * f U) from measurable_const.mul hf),
      lintegral_const_mul 2 hf, lintegral_const_mul' 2 c (by simp)]
  change _ ≤ 2 * (∫⁻ U, f U ∂ν) + 2 * (∫⁻ U, c U ∂ν)
  rw [← hsplit]
  apply lintegral_mono_ae
  filter_upwards [hg] with U hU
  have h1 := (C.norm_le U).trans (add_le_add le_rfl hU)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := h2.trans (show
    (‖D.actual forward U - D.ideal forward U‖ + g U) ^ 2 ≤
      2 * D.loss forward U + 2 * g U ^ 2 by
    unfold ClockTests.loss
    nlinarith only [sq_nonneg (‖D.actual forward U - D.ideal forward U‖ - g U)])
  dsimp only [f, c]
  exact (ENNReal.ofReal_le_ofReal h3).trans_eq (by
    rw [ENNReal.ofReal_add (by unfold ClockTests.loss; positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num)

theorem loss_le_exact (C : AppliedComparison D forward inverse) (ν : Measure Ω)
    (hexact : ∀ᵐ U ∂ν, C.read U (C.incident U) = D.ideal inverse U) :
    (∫⁻ U, ENNReal.ofReal (D.loss inverse U) ∂ν) ≤
      ∫⁻ U, ENNReal.ofReal (D.loss forward U) ∂ν := by
  apply ClockTests.inverseLoss_le_of_forward
  filter_upwards [hexact] with U hU
  simpa only [hU, sub_self, norm_zero, add_zero] using C.norm_le U

end AppliedComparison

/-- The inputs are fixed on the complete grid prior to selection. Each
forward budget is for its full column. The last old cell uses the joint
inverse before any prefix is taken. -/
theorem selection (D : ClockTests Ω μ fibre) (ν : Measure Ω)
    (old : AppliedComparison D .oldOutput .oldInverse)
    (fresh : AppliedComparison D .newOutput .newInverse)
    (joint : AppliedComparison D .jointOutput .jointInverse)
    (lastOld : AppliedComparison D .jointOutput .lastOldInverse)
    (F : ClockTest → ℝ≥0∞) (g : Ω → ℝ)
    (hold : (∫⁻ U, ENNReal.ofReal (D.loss .oldOutput U) ∂ν) ≤ F .oldOutput)
    (hfresh : (∫⁻ U, ENNReal.ofReal (D.loss .newOutput U) ∂ν) ≤ F .newOutput)
    (hjoint : (∫⁻ U, ENNReal.ofReal (D.loss .jointOutput U) ∂ν) ≤ F .jointOutput)
    (ho : ∀ᵐ U ∂ν, old.read U (old.incident U) = D.ideal .oldInverse U)
    (hn : ∀ᵐ U ∂ν, fresh.read U (fresh.incident U) = D.ideal .newInverse U)
    (hj : ∀ᵐ U ∂ν, joint.read U (joint.incident U) = D.ideal .jointInverse U)
    (hl : ∀ᵐ U ∂ν, ‖lastOld.read U (lastOld.incident U) - D.ideal .lastOldInverse U‖ ≤
      g U)
    (hoSlack : F .oldOutput ≤ F .oldInverse) (hnSlack : F .newOutput ≤ F .newInverse)
    (hjSlack : F .jointOutput ≤ F .jointInverse)
    (hlSlack : 2 * F .jointOutput +
      2 * (∫⁻ U, ENNReal.ofReal (g U ^ 2) ∂ν) ≤ F .lastOldInverse) :
    ∀ j, (∫⁻ U, ENNReal.ofReal (D.loss j U) ∂ν) ≤ F j := by
  intro j
  cases j with
  | oldOutput => exact hold
  | newOutput => exact hfresh
  | jointOutput => exact hjoint
  | oldInverse => exact (old.loss_le_exact ν ho).trans (hold.trans hoSlack)
  | newInverse => exact (fresh.loss_le_exact ν hn).trans (hfresh.trans hnSlack)
  | jointInverse => exact (joint.loss_le_exact ν hj).trans (hjoint.trans hjSlack)
  | lastOldInverse =>
    exact (lastOld.loss_le ν hl).trans ((add_le_add (mul_le_mul_of_nonneg_left hjoint (by positivity : (0 : ℝ≥0∞) ≤ 2)) le_rfl).trans hlSlack)

end QG.Scalar.Evaporation.ClockSevenQueries
