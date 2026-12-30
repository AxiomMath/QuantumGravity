import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddle

/-! The removal and restoration weights on an exact occupation column. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Oscillator Fields
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  countMiddleEmbedding_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

set_option autoImplicit false

variable {H : Hilbert} {d : ℕ}

/-- The adjoint of the ordinary capped creator removes one local quantum.
Here the input level is at most the cap, so every allowed removal remains
inside the cap. -/
theorem slowMiddle_remove_apply (T : Columns H (Occupation d)) (M : ℕ) (q : Fin d)
    (a : Occupation d) (w : T.rem.E) (ha : level a ≤ M) :
    (relativeEntry_countMiddle T M q (fun _ => 1)).adjoint (T.V a w) =
      if 0 < a q then (Real.sqrt (a q : ℝ) : ℂ) • T.V (a - step q) w else 0 := by
  simp only [relativeEntry_countMiddle, one_mul, map_sum, map_smulₛₗ, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, countMiddleEmbedding_adjoint,
    apply_ite (countMiddleEmbedding T _), map_zero, smul_ite, smul_zero]
  by_cases hq : 0 < a q
  · rw [ite_eq_left hq]
    let b := a - step q
    have hAdd : b + step q = a := tsub_add_cancel_of_le (step_le hq)
    have hLevel : level b + 1 = level a := (level_add_step b q).symm.trans (congrArg level hAdd)
    have hb : b ∈ countMiddleOccupations M := (mem_countMiddleOccupations M b).2 (by omega)
    rw [Finset.sum_eq_single_of_mem b hb]
    · have hCoord : (b q : ℝ) + 1 = (a q : ℝ) := by
        exact_mod_cast (show b q + 1 = a q by
          simpa only [Pi.add_apply, step_self] using congrFun hAdd q)
      simp only [hAdd, ite_true, hCoord]
      rfl
    · intro c _ hc
      rw [ite_eq_right (fun h => hc (add_right_cancel (h.trans hAdd.symm)))]
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right (fun he => hq ?_)]
    have hCoord : b q + 1 = a q := by
      simpa only [Pi.add_apply, step_self] using congrFun he q
    omega

/-- Product of the three ladder weights, evaluated in their actual order.
The successive occupations also apply when two or three modes coincide. -/
def slowThreeCreatorWeight (i j l : Fin d) (a : Occupation d) : ℝ :=
  Real.sqrt ((a l : ℝ) + 1) *
    Real.sqrt (((a + step l) j : ℝ) + 1) *
    Real.sqrt (((a + step l + step j) i : ℝ) + 1)

/-- The removal and restoration of mode `q` contribute a factor `a q`
against the common denominator `level a`. -/
theorem slowMiddleWeight_restore_mul (k M : ℕ) (i q j l : Fin d) (a : Occupation d)
    (hq : 0 < a q) :
    Real.sqrt (a q : ℝ) * slowMiddleWeight k M q j l (a - step q) *
        Real.sqrt (((a + step l + step j) i : ℝ) + 1) =
      ((a q : ℝ) / (level a : ℝ) * slowMultiplier k M (level a)) *
        slowThreeCreatorWeight i j l a := by
  let b := a - step q
  have hAdd : b + step q = a := tsub_add_cancel_of_le (step_le hq)
  have hLevel : level b + 1 = level a := (level_add_step b q).symm.trans (congrArg level hAdd)
  have hLevelReal : (level b : ℝ) + 1 = (level a : ℝ) := by exact_mod_cast hLevel
  have hCoord : (b q : ℝ) + 1 = (a q : ℝ) := by
    exact_mod_cast (show b q + 1 = a q by
      simpa only [Pi.add_apply, step_self] using congrFun hAdd q)
  change Real.sqrt (a q : ℝ) * slowMiddleWeight k M q j l b * _ = _
  rw [slowMiddleWeight, hLevel, hLevelReal, hCoord, hAdd]
  calc
    _ = ((Real.sqrt (a q : ℝ)) ^ 2 / (level a : ℝ) * slowMultiplier k M (level a)) *
        slowThreeCreatorWeight i j l a := by
      unfold slowThreeCreatorWeight
      ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]

end QG.Scalar.Integration.RegisteredSplitting
