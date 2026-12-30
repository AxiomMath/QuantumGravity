import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPositiveForm

/-! Selection of a common centre and a full filtered coefficient range
from the spectral law of the same finite occupation menu. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingSelectedRange

open PressureFillingPositiveForm (kineticForm kineticForm_apply kineticForm_retains)

variable {H K L P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
variable {ι : Type} [Fintype ι]

/-- The compressed kinetic form is computed by the same menu average
of squared graph readings, regardless of the orthonormal coordinates. -/
theorem kinetic_trace_sum (b : OrthonormalBasis ι ℂ H) (F : H →L[ℂ] K)
    (D : H →L[ℂ] L) (M : H →L[ℂ] P) (ε : ℝ) :
    (LinearMap.trace ℂ H (kineticForm F D M ε).toLinearMap).re =
      ∑ i, (‖F (b i)‖ ^ 2 - ε * (‖D (b i)‖ ^ 2 + ‖M (b i)‖ ^ 2)) := by
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => kineticForm_apply F D M ε (b i)

/-- A bound on the average of the diagonal graph readings is enough to
select the same physical filtered range and its inverse. -/
theorem kineticForm_retains_of_average [Nonempty ι] (b : OrthonormalBasis ι ℂ H)
    (F : H →L[ℂ] K) (D : H →L[ℂ] L) (M : H →L[ℂ] P)
    (hF : ‖F‖ ≤ 1) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    (hTrace : 2 * θ ≤ (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, (‖F (b i)‖ ^ 2 - ε * (‖D (b i)‖ ^ 2 + ‖M (b i)‖ ^ 2))) :
    ∃ (E : Submodule ℂ H) (S : Submodule ℂ K) (R : S ≃L[ℂ] E),
      θ * Module.finrank ℂ H ≤ (Module.finrank ℂ S : ℝ) ∧
      (∀ v : S, F (R v : H) = (v : K)) ∧
      ‖R.toContinuousLinearMap‖ ≤ (Real.sqrt θ)⁻¹ ∧
      ∀ v : S, ‖D (R v : H)‖ ^ 2 + ‖M (R v : H)‖ ^ 2 ≤ ε⁻¹ * ‖v‖ ^ 2 := by
  have hCard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [← kinetic_trace_sum b, mul_comm ((Fintype.card ι : ℝ)⁻¹)] at hTrace
  have h := (le_mul_inv_iff₀ hCard).mp hTrace
  rw [← Module.finrank_eq_card_basis b.toBasis] at h
  exact kineticForm_retains F D M hF hε hθ h

end QG.Scalar.Binding.PressureFillingSelectedRange
