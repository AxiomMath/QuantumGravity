import QG.Scalar.Scattering.Transport.FieldCutLevels

/-! Cut actions of split level sums and of the completed unitary. -/

noncomputable section

open ContinuousLinearMap

namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH Canonical.BindingRanges

set_option autoImplicit false

private theorem fieldCutLevelSum_split {H : Hilbert} {ι α β : Type} (P : ι → Op H)
    (hP : ∀ i, Body.project (P i)) (ha : Pairwise (fun i j => P i * P j = 0))
    (e : α ⊕ β ≃ ι) :
    fieldCutLevelSum P = fieldCutLevelSum (fun a => P (e (.inl a))) +
      fieldCutLevelSum (fun b => P (e (.inr b))) := by
  apply ContinuousLinearMap.ext
  intro v
  have hLeft := fieldCutLevelSum_hasSum (fun a => P (e (.inl a)))
    (fun a => hP _) (fun _ _ hab => ha (fun he => hab (Sum.inl.inj (e.injective he)))) v
  have hRight := fieldCutLevelSum_hasSum (fun b => P (e (.inr b)))
    (fun b => hP _) (fun _ _ hab => ha (fun he => hab (Sum.inr.inj (e.injective he)))) v
  have hSum : HasSum (fun a => P (e a) v)
      (fieldCutLevelSum (fun a => P (e (.inl a))) v +
        fieldCutLevelSum (fun b => P (e (.inr b))) v) :=
    HasSum.sum (f := fun a => P (e a) v) hLeft hRight
  exact (fieldCutLevelSum_hasSum P hP ha v).unique (e.hasSum_iff.mp hSum)

private def headTailEquiv (ι : Type) : ι ⊕ (ℕ × ι) ≃ ℕ × ι where
  toFun := Sum.elim (fun i => (0, i)) (fun a => (a.1 + 1, a.2))
  invFun
    | (0, i) => .inl i
    | (n + 1, i) => .inr (n, i)
  left_inv := by rintro (i | ⟨n, i⟩) <;> rfl
  right_inv := by rintro ⟨_ | _, i⟩ <;> rfl

/-- Assemble the action of a chain from its head and successor sums. -/
theorem FieldCutAction.levelSum_head_tail {c : Constants} {x : Realized c} {ι : Type}
    (P : ℕ × ι → Op x.H) (hP : ∀ i, Body.project (P i))
    (ha : Pairwise (fun i j => P i * P j = 0))
    (hhead : FieldCutAction x (fieldCutLevelSum (fun i => P (0, i))))
    (htail : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ι => P (a.1 + 1, a.2)))) :
    FieldCutAction x (fieldCutLevelSum P) := by
  rw [fieldCutLevelSum_split P hP ha (headTailEquiv ι)]
  exact hhead.add htail

private def lastBoolEquiv : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × (ℕ × Bool) where
  toFun := Sum.elim (fun a => (a.1, a.2, true)) (fun a => (a.1, a.2, false))
  invFun
    | (n, i, true) => .inl (n, i)
    | (n, i, false) => .inr (n, i)
  left_inv := by rintro (⟨n, i⟩ | ⟨n, i⟩) <;> rfl
  right_inv := by rintro ⟨n, i, _ | _⟩ <;> rfl

/-- Split the two sides of the last Boolean coordinate without swapping the natural indices. -/
theorem FieldCutAction.levelSum_bool {c : Constants} {x : Realized c}
    (P : ℕ × (ℕ × Bool) → Op x.H) (hP : ∀ i, Body.project (P i))
    (ha : Pairwise (fun i j => P i * P j = 0))
    (htrue : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => P (a.1, a.2, true))))
    (hfalse : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => P (a.1, a.2, false)))) :
    FieldCutAction x (fieldCutLevelSum P) := by
  rw [fieldCutLevelSum_split P hP ha lastBoolEquiv]
  exact htrue.add hfalse

section Completion

variable {c : Constants} {x : Realized c} {ι κ : Type} {S T : Iso x.H x.H}
  (U : Unitary x.H x.H) (C : Chain x ι S) (D : Chain x κ T)

/-- The difference from the composed shifts is tested whenever it lies in the target total. -/
theorem FieldCutAction.of_completion
    (hC : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ι => C.level a.1 a.2)))
    (hD : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × κ => D.level a.1 a.2)))
    (h : ∀ v, fieldCutLevelSum (fun a : ℕ × κ => D.level a.1 a.2)
        (U v - T (S.toContinuousLinearMap.adjoint v)) = U v - T (S.toContinuousLinearMap.adjoint v)) :
    FieldCutAction x (unitaryOp U - 1) := by
  let A := T.toContinuousLinearMap
  let B := S.toContinuousLinearMap.adjoint
  let Q := fieldCutLevelSum (fun a : ℕ × κ => D.level a.1 a.2)
  have hQ : Q * (unitaryOp U - A * B) = unitaryOp U - A * B := by
    apply ContinuousLinearMap.ext
    exact h
  have hDifference : FieldCutAction x (unitaryOp U - A * B) := by
    rw [← hQ]
    exact hD.mul _
  have hShifts : FieldCutAction x (A * B - 1) := by
    have hIdentity : (A - 1) * B + (B - 1) = A * B - 1 := by
      rw [sub_mul, one_mul, sub_add_sub_cancel]
    rw [← hIdentity]
    exact ((hD.chain_levelSum D).1.mul B).add (hC.chain_levelSum C).2
  simpa only [sub_add_sub_cancel] using hDifference.add hShifts

/-- A sum of target head outputs supplies the fixed-range hypothesis of the completion. -/
theorem FieldCutAction.of_completion_hasSum
    (hC : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ι => C.level a.1 a.2)))
    (hD : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × κ => D.level a.1 a.2)))
    (h : ∀ v, HasSum (fun i => D.level 0 i (U v))
      (U v - T (S.toContinuousLinearMap.adjoint v))) :
    FieldCutAction x (unitaryOp U - 1) := by
  apply FieldCutAction.of_completion U C D hC hD
  intro v
  let P (a : ℕ × κ) := D.level a.1 a.2
  let Q := fieldCutLevelSum P
  have hQ : IsSelfAdjoint Q := (fieldCutLevelSum_project P).1
  have hTerm (i : κ) : Q (D.level 0 i (U v)) = D.level 0 i (U v) := by
    have he : D.level 0 i * Q = D.level 0 i := fieldCutLevelSum_recover P (0, i) (D.projection 0 i)
    have hm : Q * D.level 0 i = D.level 0 i := by
      simpa only [star_mul, hQ.star_eq, (D.projection 0 i).1.star_eq] using congrArg star he
    exact DFunLike.congr_fun hm (U v)
  exact ((h v).mapL Q).unique ((h v).congr_fun hTerm)

end Completion

section CanonicalCompletions

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

/-- The assigned head sums to the transported fixed projection in the binding completion. -/
theorem FieldCutAction.binding (D : Binding M)
    (hFirst : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.firstChain.level a.1 a.2)))
    (hAssigned : FieldCutAction x (fieldCutLevelSum
      (fun a : ℕ × (ℕ × ℕ) => D.assignedChain.level a.1 a.2))) :
    FieldCutAction x (unitaryOp f.binding - 1) := by
  apply FieldCutAction.of_completion_hasSum f.binding D.firstChain D.assignedChain hFirst hAssigned
  intro v
  have hCover (m : ℕ) : HasSum (fun i => D.assignedChain.level 0 (m, i) (f.binding v))
      (f.binding (D.compression.fixed m v)) := by
    simpa only [D.assignedHead, pullOp, unitaryOp, mul_apply_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.symm_apply_apply] using
      (D.assignedCover m v).mapL (unitaryOp f.binding)
  have hTotal : HasSum (fun j : ℕ × ℕ => D.assignedChain.level 0 j (f.binding v))
      (fieldCutLevelSum (fun j : ℕ × ℕ => D.assignedChain.level 0 j) (f.binding v)) :=
    fieldCutLevelSum_hasSum (H := x.H) (fun j : ℕ × ℕ => D.assignedChain.level 0 j)
      (D.assignedChain.projection 0)
      (fun i j hij => D.assignedChain.apart (show (0, i) ≠ (0, j) from
        fun e => hij (congrArg Prod.snd e))) (f.binding v)
  have hOuter : HasSum (fun m => f.binding (D.compression.fixed m v)) (f.binding (M.fixed v)) :=
    (D.compression.fixedSum v).mapL (unitaryOp f.binding)
  have hHead := (hTotal.prod_fiberwise hCover).unique hOuter
  have hDifference : f.binding v - M.I₂ (M.I₁.toContinuousLinearMap.adjoint v) =
      f.binding (M.fixed v) := by
    rw [M.completion.2.2 v, add_sub_cancel_right]
  rw [hDifference]
  simpa only [hHead] using hTotal

/-- The target head of the moving completion is the given late sum of the old image. -/
theorem FieldCutAction.occupied {Q : ℕ → Op x.H} {O : Canonical.LateRanges.OldImage M Q}
    (D : Moving O)
    (hOld : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.oldChain.level a.1 a.2)))
    (hLate : FieldCutAction x (fieldCutLevelSum (fun a : ℕ × ℕ => D.lateChain.level a.1 a.2))) :
    FieldCutAction x (unitaryOp f.occupied - 1) := by
  apply FieldCutAction.of_completion_hasSum f.occupied D.oldChain D.lateChain hOld hLate
  intro v
  have hHead : f.occupied v - D.Ilate (D.Iold.toContinuousLinearMap.adjoint v) =
      f.occupied (O.image v) := by
    rw [D.orbit v, add_sub_cancel_right]
  rw [hHead, D.lateHead]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using O.original (f.occupied v)

end CanonicalCompletions

end QG.Scalar.Scattering
