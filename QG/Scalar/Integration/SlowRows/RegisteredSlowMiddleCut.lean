import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleRead
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

/-! The bounded right diagonal of the occupied three-creator row. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Oscillator Fields
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  countMiddleEmbedding_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private wickOccupation_total wickOccupationCut wickOccupationCut_apply
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

set_option autoImplicit false

variable {H : Hilbert} {d : ℕ}

/-- The right multiplier on local occupations through the annular cap.
The complementary spectator is unchanged. -/
def slowMiddleDiagonal (T : Columns H (Occupation d)) (k M : ℕ) : Op H :=
  ∑ a ∈ countMiddleOccupations M,
    (slowMultiplier k M (level a) : ℂ) •
      (countMiddleEmbedding T a).comp (countMiddleEmbedding T a).adjoint

theorem slowMiddleDiagonal_apply (T : Columns H (Occupation d)) (k M : ℕ)
    (a : Occupation d) (w : T.rem.E) :
    slowMiddleDiagonal T k M (T.V a w) =
      if level a ≤ M then (slowMultiplier k M (level a) : ℂ) • T.V a w else 0 := by
  simp only [slowMiddleDiagonal, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    countMiddleEmbedding_adjoint, apply_ite (countMiddleEmbedding T _), map_zero, smul_ite,
    smul_zero, Finset.sum_ite_eq', mem_countMiddleOccupations]
  rfl

/-- Sum of the bounded compositions with one removal on the right. -/
def slowMiddleSum (T : Columns H (Occupation d)) (k M : ℕ) (i j l : Fin d) : Op H :=
  ∑ q : Fin d, (relativeEntry_countMiddle T (M+2) i (fun _ => 1)).comp
    ((slowMiddle T k M q j l).comp (relativeEntry_countMiddle T M q (fun _ => 1)).adjoint)

theorem slowMiddleSum_apply (T : Columns H (Occupation d)) (k M : ℕ) (i j l : Fin d) (u : H.E) :
    slowMiddleSum T k M i j l u =
      ∑ q : Fin d, relativeEntry_countMiddle T (M+2) i (fun _ => 1)
        (slowMiddle T k M q j l ((relativeEntry_countMiddle T M q (fun _ => 1)).adjoint u)) := by
  simp only [slowMiddleSum, sum_apply, ContinuousLinearMap.comp_apply]

/-- The three ordinary creators share the enlarged cap and act in the
order `l, j, i`. -/
def slowThreeCreatorOp (T : Columns H (Occupation d)) (M : ℕ) (i j l : Fin d) : Op H :=
  (relativeEntry_countMiddle T (M+2) i (fun _ => 1)).comp
    ((relativeEntry_countMiddle T (M+2) j (fun _ => 1)).comp
      (relativeEntry_countMiddle T (M+2) l (fun _ => 1)))

private theorem slowMiddleSum_comp_cut (T : Columns H (Occupation d)) (k M : ℕ)
    (i j l : Fin d) :
    (slowMiddleSum T k M i j l).comp (wickOccupationCut T M) =
      (slowThreeCreatorOp T M i j l).comp (slowMiddleDiagonal T k M) := by
  apply onTotal (wickOccupation_total T)
  rintro ⟨a, w⟩
  simp only [ContinuousLinearMap.comp_apply, wickOccupationCut_apply, slowMiddleDiagonal_apply]
  by_cases ha : level a ≤ M
  · rw [ite_eq_left ha, ite_eq_left ha, map_smul, slowMiddleSum_apply]
    exact slowMiddle_read_sum T k M i j l a w ha
  · rw [ite_eq_right ha, ite_eq_right ha, map_zero, map_zero]

end QG.Scalar.Integration.RegisteredSplitting
