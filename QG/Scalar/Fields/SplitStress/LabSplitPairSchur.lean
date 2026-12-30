import QG.Scalar.Fields.SplitStress.LabSplitMixedModes
import QG.Scalar.Fields.SplitStress.LabSplitHigherSchur

/-! Schur bounds on the two fixed spin fibres of a mixed normal kernel. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private singleSpinSet singleSpinSet_mem singleSpin_integral mixedPairLift_measurable
  from QG.Scalar.Fields.SplitStress.LabSplitMixedModes

set_option autoImplicit false

variable {H : Hilbert}

/-- Each active spin fibre has counting mass one, so the two momentum
marginal bounds give the same Schur bound on mode measure. -/
theorem labSplit_pairLift_schur (S : Sectors H) {h : ℝ} (hh : 0 < h) (i i' : Component)
    {F : MomentumPair → ℂ} {B : ℝ} (hF : Measurable F) (hB : 0 ≤ B)
    (hRow : ∀ k, Integrable (fun l => ‖F (k, l)‖) volume ∧ (∫ l, ‖F (k, l)‖) ≤ B)
    (hCol : ∀ k, Integrable (fun l => ‖F (l, k)‖) volume ∧ (∫ l, ‖F (l, k)‖) ≤ B) :
    ∃ T : Op H, ‖T‖ ≤ movingRemovalConstant 1 * movingRemovalConstant 1 * B ∧
      ∀ v w, ⟪v,T w⟫_ℂ =
        normal S (pairLift (d := 1) (e := 1) rfl i i' F) v (graphInverse (S.jointEnergy h 1) 3 w) := by
  let K := pairLift (d := 1) (e := 1) rfl i i' F
  have hK : Measurable K := mixedPairLift_measurable i i' hF
  refine labSplitHigherSchur_jointEnergy S hh (by decide : 1 + 1 ≤ 4)
    hK hK.norm (fun _ => norm_nonneg _) (fun _ => le_rfl) hB ?_ ?_
  · intro x
    by_cases hx : x.2 0 = i
    · have he : (fun y => ‖K (x, y)‖) =
          (singleSpinSet i').indicator (fun y => ‖F (x.1 0, y.1 0)‖) := by
        funext y
        by_cases hy : y.2 0 = i' <;>
          simp [K, labSplit_pairLift_one_apply, hx, hy, Set.indicator, singleSpinSet_mem]
      rw [he]
      obtain ⟨hi, heq⟩ := singleSpin_integral i' (hRow (x.1 0)).1
      exact ⟨hi, heq.trans_le (hRow (x.1 0)).2⟩
    · simp [K, labSplit_pairLift_one_apply, hx, hB]
  · intro y
    by_cases hy : y.2 0 = i'
    · have he : (fun x => ‖K (x, y)‖) =
          (singleSpinSet i).indicator (fun x => ‖F (x.1 0, y.1 0)‖) := by
        funext x
        by_cases hx : x.2 0 = i <;>
          simp [K, labSplit_pairLift_one_apply, hx, hy, Set.indicator, singleSpinSet_mem]
      rw [he]
      obtain ⟨hi, heq⟩ := singleSpin_integral i (hCol (y.1 0)).1
      exact ⟨hi, heq.trans_le (hCol (y.1 0)).2⟩
    · simp [K, labSplit_pairLift_one_apply, hy, hB]

end QG.Scalar.Fields
