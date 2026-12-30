import QG.Witness.Processing
import QG.Witness.Split
import QG.Scalar.BlackHoles.Records.Memory.Units

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {H K : Hilbert} {α : Type} [Fintype α]

/-- An isometric column retaining all branches in the coordinate register. -/
def columnIso (v : α → Between H K) (hv : ∀ x, ∑ j, ‖v j x‖ ^ 2 = ‖x‖ ^ 2) :
    Iso H (joint K α) := by
  let W := stack v (fun _ => (hasSum_fintype _).summable) (fun x => by rw [tsum_fintype, hv])
  refine { toLinearMap := W.toLinearMap, norm_map' := fun x => ?_ }
  change ‖W x‖ = ‖x‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ∑' j, ‖W x j‖ ^ 2 := (idleSquare (W x)).tsum_eq.symm
    _ = _ := by
      change (∑' j, ‖v j x‖ ^ 2) = _
      rw [tsum_fintype, hv]

@[simp] theorem columnIso_apply (v : α → Between H K)
    (hv : ∀ x, ∑ j, ‖v j x‖ ^ 2 = ‖x‖ ^ 2) (x : H.E) (j : α) :
    columnIso v hv x j = v j x := rfl

private def discardColumns (K : Hilbert) (α : Type) [Fintype α] : Channel (joint K α) K :=
  firstChannel (LinearIsometryEquiv.refl ℂ (joint K α).E)

/-- The channel of a complete column after discarding the branch register. -/
def columnChannel (v : α → Between H K) (hv : ∀ x, ∑ j, ‖v j x‖ ^ 2 = ‖x‖ ^ 2) :
    Channel H K :=
  process (discardColumns K α) (columnIso v hv)

theorem columnChannel_pull (v : α → Between H K) (hv : ∀ x, ∑ j, ‖v j x‖ ^ 2 = ‖x‖ ^ 2)
    (T : Op K) :
    (columnChannel v hv).pull T =
      sandwich (columnIso v hv).toContinuousLinearMap (amplify α T) := by
  have h : (discardColumns K α).pull T = amplify α T := by
    apply ContinuousLinearMap.ext
    intro x
    exact firstChannelApply (LinearIsometryEquiv.refl ℂ (joint K α).E) T x
  change sandwich (columnIso v hv).toContinuousLinearMap ((discardColumns K α).pull T) = _
  rw [h]

theorem column_read (v : α → Between H K) (hv : ∀ x, ∑ j, ‖v j x‖ ^ 2 = ‖x‖ ^ 2)
    (T : Op K) (x y : H.E) :
    ⟪x, (columnChannel v hv).pull T y⟫_ℂ = ∑ j, ⟪v j x, T (v j y)⟫_ℂ := by
  rw [columnChannel_pull, sandwichEntry]
  exact (lp.hasSum_inner (columnIso v hv x) (amplify α T (columnIso v hv y))).unique
    (hasSum_fintype (fun j => ⟪v j x, T (v j y)⟫_ℂ))

/-- Complete error on every input promise, measured in the designated digit basis. -/
theorem column_distance {d : ℕ} (v w : α → Between (Dits d) K)
    (hv : ∀ x, ∑ j, ‖v j x‖ ^ 2 = ‖x‖ ^ 2) (hw : ∀ x, ∑ j, ‖w j x‖ ^ 2 = ‖x‖ ^ 2)
    (S : Set (State (Dits d))) :
    completeError (columnChannel v hv) (columnChannel w hw) S ≤
      2 * Real.sqrt (∑ i : Fin d, ∑ j, ‖v j (ket i) - w j (ket i)‖ ^ 2) := by
  let J := columnIso v hv
  let Y := columnIso w hw
  let D := J.toContinuousLinearMap - Y.toContinuousLinearMap
  refine (processedDistance (discardColumns K α) J Y S).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (norm_le_columns (EuclideanSpace.basisFun (Fin d) ℂ) D).trans_eq ?_
  unfold columnNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (idleSquare (D (ket i))).unique (hasSum_fintype (fun j => ‖v j (ket i) - w j (ket i)‖ ^ 2))

end QG.Scalar.Records
