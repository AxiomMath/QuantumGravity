import QG.Scalar.Laboratory.Resets.PathResetHeadPowers
import QG.Scalar.Laboratory.Resets.ResetSchwartzExchange

/-! Integer number powers of the finite configuration, shear and exchange chart. -/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Geometry.PriorGaussian
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber

variable {n : ℕ}

/-- The finite reset chart and its inverse preserve the maximal graph of
each integer power of one plus number. -/
theorem pathResetCoordinateChart_numberPowers
    (e : Coord n ≃L[ℝ] Coord n) (M : Coord n →L[ℝ] Coord n) (hM : M.adjoint = M) (d : ℕ) :
    let U : Unitary (oscillatorSpace n) (oscillatorSpace n) :=
      ((quadraticPhase (-1) M).symm.trans (linearChange e)).trans
        (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      (∀ {x w}, Graph (numberOp one_pos (coordinateId n) d) x w →
        ∃ y, Graph (numberOp one_pos (coordinateId n) d) (U x) y ∧ ‖y‖ ≤ A * ‖w‖) ∧
      (∀ {x w}, Graph (numberOp one_pos (coordinateId n) d) x w →
        ∃ y, Graph (numberOp one_pos (coordinateId n) d) (U.symm x) y ∧ ‖y‖ ≤ B * ‖w‖) := by
  let h₁ : (1 : ℝ) ≠ 0 := one_ne_zero
  let hNeg : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr h₁
  let T : ResetSchwartzOp n := (resetExchangeSchwartz (n := n) h₁).comp
    ((resetConfigurationSchwartz e).comp (resetShearSchwartz (-1) (-M)))
  let S : ResetSchwartzOp n := (resetShearSchwartz (-1) M).comp
    ((resetConfigurationSchwartz e.symm).comp (resetExchangeInvSchwartz (n := n) h₁))
  have hT : ResetSchwartzPreservesLadders T := (resetExchange_preservesLadders h₁).comp
    ((resetConfiguration_preservesLadders e).comp
      (resetShear_preservesLadders hNeg (-M) (by rw [map_neg, hM])))
  have hS : ResetSchwartzPreservesLadders S := (resetShear_preservesLadders hNeg M hM).comp
    ((resetConfiguration_preservesLadders e.symm).comp (resetExchangeInv_preservesLadders h₁))
  intro U
  have hU (f : 𝓢(Coord n, ℂ)) : (T f).toLp 2 volume = U (f.toLp 2 volume) := by
    simp only [T, ContinuousLinearMap.comp_apply, resetExchangeSchwartz_toLp,
      resetConfigurationSchwartz_toLp, resetShearSchwartz_inverse_toLp]
    rfl
  have hUi (f : 𝓢(Coord n, ℂ)) : (S f).toLp 2 volume = U.symm (f.toLp 2 volume) := by
    simp only [S, ContinuousLinearMap.comp_apply, resetShearSchwartz_toLp,
      resetConfigurationSchwartz_inverse_toLp, resetExchangeInvSchwartz_toLp]
    rfl
  obtain ⟨A, hA, hG⟩ := pathResetHead_numberPowers hT U hU d
  obtain ⟨B, hB, hGi⟩ := pathResetHead_numberPowers hS U.symm hUi d
  exact ⟨A, B, hA, hB, hG, hGi⟩

end QG.Scalar.Laboratory
