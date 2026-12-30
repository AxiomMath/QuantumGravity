import QG.Scalar.Laboratory.Resets.ResetAmplifiedNumberGraph
import QG.Scalar.Laboratory.Resets.ResetNumberRotation
import QG.Scalar.Laboratory.Resets.SelectedResetRotation

/-! Uniform first number control during the selected reset rotation. -/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Spectral Geometry.PriorGaussian
open private num from QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph

variable {n : ℕ}

/-- Change the field chart, rotate the selected four field and memory
pairs, then undo the field chart on the same joined carrier. -/
def resetSelectedHead
    (J : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n + 4)))
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ) :
    Unitary (oscillatorSpace (n + 4)) (oscillatorSpace (n + 4)) :=
  let V := pathLiftRotation J U
  (V.trans (coordinateUnitary (selectedResetRotation i θ))).trans V.symm

/-- The configuration, shear and exchange chart of the normalized reset
and its inverse each preserve the maximal first number graph. -/
theorem resetCoordinateChart_firstNumberGraphs
    (e : Coord n ≃L[ℝ] Coord n) (M : Coord n →L[ℝ] Coord n) (hM : M.adjoint = M) :
    let U : Unitary (oscillatorSpace n) (oscillatorSpace n) :=
      ((quadraticPhase (-1) M).symm.trans (linearChange e)).trans
        (resetCoordinateExchange n (one_ne_zero : (1 : ℝ) ≠ 0))
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      (∀ {x w}, Graph (num n) x w → ∃ y, Graph (num n) (U x) y ∧ ‖y‖ ≤ A * ‖w‖) ∧
      (∀ {x w}, Graph (num n) x w → ∃ y, Graph (num n) (U.symm x) y ∧ ‖y‖ ≤ B * ‖w‖) := by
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
  obtain ⟨A, hA, hG⟩ := resetHead_firstNumberGraph hT U hU
  obtain ⟨B, hB, hGi⟩ := resetHead_firstNumberGraph hS U.symm hUi
  exact ⟨A, B, hA, hB, hG, hGi⟩

section Selected

variable
    (J : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n + 4)))
    (hVac : J.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n + 4))
    (hWeyl : ∀ (q p : Coord n) (r s : Coord 4),
      J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        J.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 r s)) =
          unitaryOp (H := oscillatorSpace (n + 4))
            (weylCoord 1 (joinCoord q r) (joinCoord p s)))
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n)) (i : Fin 4 ↪ Fin n)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : ∀ {x w}, Graph (num n) x w → ∃ y, Graph (num n) (U x) y ∧ ‖y‖ ≤ A * ‖w‖)
    (hUi : ∀ {x w}, Graph (num n) x w → ∃ y, Graph (num n) (U.symm x) y ∧ ‖y‖ ≤ B * ‖w‖)

include hVac hWeyl hA hB hU hUi in
/-- On the original field and its four memory slots, the middle selected
rotation preserves the number graph exactly at every angle. -/
theorem resetSelectedHead_firstNumberGraph (θ : Fin 4 → ℝ) {x w}
    (hw : Graph (num (n + 4)) x w) :
    ∃ y, Graph (num (n + 4)) (resetSelectedHead J U i θ x) y ∧
      ‖y‖ ≤ ((B + 1) * (A + 1)) * ‖w‖ := by
  let V := pathLiftRotation J U
  have hBasis := joinedHermite_pair J hVac hWeyl
  have hPair (u : (oscillatorSpace n).E) (v : (oscillatorSpace 4).E) :
      V.symm (J.pair u v) = J.pair (U.symm u) v := by
    apply V.symm_apply_eq.mpr
    rw [show V = pathLiftRotation J U from rfl, pathLiftRotation_pair, U.apply_symm_apply]
  obtain ⟨v, hv, hvNorm⟩ := resetAmplified_firstNumberGraph J hBasis
    U V (pathLiftRotation_pair J U) hA hU hw
  let R : Unitary (oscillatorSpace (n + 4)) (oscillatorSpace (n + 4)) :=
    coordinateUnitary (selectedResetRotation i θ)
  have hr : Graph (num (n + 4)) (R (V x)) (R v) :=
    coordinateNumber_rotation (selectedResetRotation i θ) 1 hv
  obtain ⟨y, hy, hyNorm⟩ := resetAmplified_firstNumberGraph J hBasis U.symm V.symm hPair hB hUi hr
  rw [R.norm_map] at hyNorm
  exact ⟨y, hy, hyNorm.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hvNorm (by positivity))⟩

include hVac hWeyl hA hB hU hUi in
/-- The same two chart bounds give one constant for all rotation angles
and all numbers of additionally appended untouched coordinates. -/
theorem resetSelected_firstNumberGraph
    (m : ℕ) (C : Split (oscillatorSpace (n + 4)) (oscillatorSpace m) (oscillatorSpace (n + 4 + m)))
    (hCV : C.pair (coordinateVacuum (n + 4)) (coordinateVacuum m) = coordinateVacuum (n + 4 + m))
    (hCW : ∀ (q p : Coord (n + 4)) (r s : Coord m),
      C.left.pull (unitaryOp (H := oscillatorSpace (n + 4)) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 r s)) =
          unitaryOp (H := oscillatorSpace (n + 4 + m))
            (weylCoord 1 (joinCoord q r) (joinCoord p s)))
    (θ : Fin 4 → ℝ) {x w} (hw : Graph (num (n + 4 + m)) x w) :
    ∃ y, Graph (num (n + 4 + m)) (pathLiftRotation C (resetSelectedHead J U i θ) x) y ∧
      ‖y‖ ≤ ((B + 1) * (A + 1) + 1) * ‖w‖ :=
  resetAmplified_firstNumberGraph C (joinedHermite_pair C hCV hCW) (resetSelectedHead J U i θ)
    _ (pathLiftRotation_pair C _) (by positivity : 0 ≤ (B + 1) * (A + 1))
    (fun h => resetSelectedHead_firstNumberGraph J hVac hWeyl U i hA hB hU hUi θ h) hw

end Selected

end QG.Scalar.Laboratory
