import QG.Scalar.Laboratory.Resets.PathResetChartPowers
import QG.Scalar.Laboratory.Resets.PathResetPowerAmplification
import QG.Scalar.Laboratory.Resets.ResetSelectedNumberGraph

/-! All number powers on the selected physical head with the four memory planes. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Geometry.PriorGaussian
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber

/-- The same chart and its inverse control each maximal number power
through the actual four-plane rotation, uniformly in the angles. -/
theorem pathResetSelectedHead_numberPowers {n : ℕ}
    (J : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n + 4)))
    (hVac : J.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n + 4))
    (hWeyl : ∀ (q p : Coord n) (r s : Coord 4),
      J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        J.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 r s)) =
          unitaryOp (H := oscillatorSpace (n + 4))
            (weylCoord 1 (joinCoord q r) (joinCoord p s)))
    (e : Coord n ≃L[ℝ] Coord n) (M : Coord n →L[ℝ] Coord n) (hM : M.adjoint = M)
    (i : Fin 4 ↪ Fin n) (d : ℕ) :
    let U : Unitary (oscillatorSpace n) (oscillatorSpace n) :=
      ((quadraticPhase (-1) M).symm.trans (linearChange e)).trans
        (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
    ∃ G ≥ (0 : ℝ), ∀ θ {x w},
      Graph (numberOp one_pos (coordinateId (n + 4)) d) x w →
        ∃ y, Graph (numberOp one_pos (coordinateId (n + 4)) d)
          (resetSelectedHead J U i θ x) y ∧ ‖y‖ ≤ G * ‖w‖ := by
  intro U
  obtain ⟨A, B, hA, hB, hU, hUi⟩ := pathResetCoordinateChart_numberPowers e M hM d
  let V := pathLiftRotation J U
  have hBasis := joinedHermite_pair J hVac hWeyl
  have hPair (u : (oscillatorSpace n).E) (v : (oscillatorSpace 4).E) :
      V.symm (J.pair u v) = J.pair (U.symm u) v := by
    apply V.symm_apply_eq.mpr
    rw [show V = pathLiftRotation J U from rfl, pathLiftRotation_pair, U.apply_symm_apply]
  have hA₀ := zero_le_one.trans hA
  have hB₀ := zero_le_one.trans hB
  refine ⟨(2 ^ d * (B + 1)) * (2 ^ d * (A + 1)), by positivity, ?_⟩
  intro θ x w hw
  obtain ⟨v, hv, hvNorm⟩ := resetAmplified_numberPowerGraph J hBasis
    U V (pathLiftRotation_pair J U) d hA₀ hU hw
  let R : Unitary (oscillatorSpace (n + 4)) (oscillatorSpace (n + 4)) :=
    coordinateUnitary (selectedResetRotation i θ)
  have hr : Graph (numberOp one_pos (coordinateId (n + 4)) d) (R (V x)) (R v) :=
    coordinateNumber_rotation (selectedResetRotation i θ) d hv
  obtain ⟨y, hy, hyNorm⟩ := resetAmplified_numberPowerGraph J hBasis U.symm V.symm
    hPair d hB₀ hUi hr
  rw [R.norm_map] at hyNorm
  rw [mul_assoc (2 ^ d * (B + 1))]
  exact ⟨y, hy, hyNorm.trans (mul_le_mul_of_nonneg_left hvNorm (by positivity))⟩

end QG.Scalar.Laboratory
