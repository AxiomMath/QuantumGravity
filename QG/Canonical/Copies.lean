import QG.ScalarModel.Processes

/-! Whole output copies before either cut. The completed algebraic tensor
product is determined by its inner product and total elementary tensors.
Each normal unital pull acts on exactly its own factor. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Canonical
open ScalarModel

variable {K H : Hilbert} {ι : Type} [Fintype ι] [DecidableEq ι]

structure Copies (C : ι → Channel H K) where
  tensor : (ι → K.E) → H.E
  pairing : ∀ u v, ⟪tensor u,tensor v⟫_ℂ = ∏ i, ⟪u i,v i⟫_ℂ
  full : Dense (Submodule.span ℂ (Set.range tensor) : Set H.E)
  act : ∀ i A u, (C i).pull A (tensor u) = tensor (Function.update u i (A (u i)))

variable {C : ι → Channel H K} (J : Copies C)

include J in
theorem Copies.mul (i : ι) (A B : Op K) :
    (C i).pull (A*B) = (C i).pull A * (C i).pull B := by
  apply ContinuousLinearMap.ext_on J.full
  rintro _ ⟨u,rfl⟩
  simp only [mul_apply_eq_comp, J.act, Function.update_self,
    Function.update_idem]

include J in
theorem Copies.observable (i : ι) (l : List (Op K)) :
    (C i).pull l.prod = (l.map (C i).pull).prod := by
  induction l with
  | nil => exact (C i).total
  | cons A l ih => rw [List.prod_cons, J.mul, ih, List.map_cons, List.prod_cons]

include J in
theorem Copies.adjoint (i : ι) (A : Op K) :
    (C i).pull A.adjoint = ((C i).pull A).adjoint := by
  apply ContinuousLinearMap.ext_on J.full
  rintro _ ⟨u,rfl⟩
  have eq : innerSL ℂ ((C i).pull A.adjoint (J.tensor u)) =
      innerSL ℂ (((C i).pull A).adjoint (J.tensor u)) := by
    apply ContinuousLinearMap.ext_on J.full
    rintro _ ⟨v,rfl⟩
    rw [innerSL_apply_apply, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
        J.act, J.act, J.pairing, J.pairing]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      rw [Function.update_self, Function.update_self, ContinuousLinearMap.adjoint_inner_left]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  exact ext_inner_right ℂ (fun v => DFunLike.congr_fun eq v)

end QG.Canonical
