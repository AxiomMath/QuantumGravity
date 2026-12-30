import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Real completion of dual configuration and momentum directions. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ContinuousLinearMap

variable {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]

/-- Extend the momentum block of an isotropic frame to a symmetric shear
using its actual dual coordinate map. The correction removes the duplicate
component on the operated span. -/
def resetSymmetricExtension (U W : A →L[ℝ] E) (R : E →L[ℝ] A) : E →L[ℝ] E :=
  W.comp R + (W.comp R).adjoint - R.adjoint.comp ((U.adjoint.comp W).comp R)

theorem resetSymmetricExtension_adjoint (U W : A →L[ℝ] E) (R : E →L[ℝ] A)
    (his : (U.adjoint.comp W).adjoint = U.adjoint.comp W) :
    (resetSymmetricExtension U W R).adjoint = resetSymmetricExtension U W R := by
  unfold resetSymmetricExtension
  simp only [map_add, map_sub, adjoint_comp, adjoint_adjoint] at his ⊢
  ext v
  simp only [sub_apply, add_apply, comp_apply]
  have h : W.adjoint (U (R v)) = U.adjoint (W (R v)) := DFunLike.congr_fun his (R v)
  rw [h, add_comm (W (R v)) (R.adjoint (W.adjoint v))]

theorem resetSymmetricExtension_apply (U W : A →L[ℝ] E) (R : E →L[ℝ] A)
    (hR : R.comp U = ContinuousLinearMap.id ℝ A)
    (his : (U.adjoint.comp W).adjoint = U.adjoint.comp W) (a : A) :
    resetSymmetricExtension U W R (U a) = W a := by
  have hp : R (U a) = a := DFunLike.congr_fun hR a
  have h : W.adjoint (U a) = U.adjoint (W a) := by
    simpa only [adjoint_comp, adjoint_adjoint, comp_apply] using DFunLike.congr_fun his a
  simp only [resetSymmetricExtension, sub_apply, add_apply, comp_apply, adjoint_comp, hp, h,
    add_sub_cancel_right]

/-- A shear on phase space and its exact inverse. -/
def resetRemoveMomentum (M : E →L[ℝ] E) : (E × E) ≃L[ℝ] E × E where
  toFun z := (z.1, z.2 - M z.1)
  invFun z := (z.1, z.2 + M z.1)
  left_inv z := Prod.ext rfl (sub_add_cancel _ _)
  right_inv z := Prod.ext rfl (add_sub_cancel_right _ _)
  map_add' a b := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' t a := Prod.ext rfl (by
    change t • a.2 - M (t • a.1) = t • (a.2 - M a.1)
    rw [map_smul, smul_sub])
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (M.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (M.continuous.comp continuous_fst))

theorem resetRemoveMomentum_symplectic (M : E →L[ℝ] E) (hM : M.adjoint = M) (z y : E × E) :
    let F := resetRemoveMomentum M
    ⟪(F z).2, (F y).1⟫_ℝ - ⟪(F z).1, (F y).2⟫_ℝ = ⟪z.2,y.1⟫_ℝ - ⟪z.1,y.2⟫_ℝ := by
  change ⟪z.2-M z.1,y.1⟫_ℝ - ⟪z.1,y.2-M y.1⟫_ℝ = _
  rw [inner_sub_left, inner_sub_right, ← M.adjoint_inner_right, hM]
  ring

/-- The isotropic frame's configuration axes become pure configuration
translations. The original dual momentum axes are fixed by the same shear. -/
theorem resetRemoveMomentum_axes (U W : A →L[ℝ] E) (R : E →L[ℝ] A)
    (hR : R.comp U = ContinuousLinearMap.id ℝ A)
    (his : (U.adjoint.comp W).adjoint = U.adjoint.comp W) (a b : A) :
    let F := resetRemoveMomentum (resetSymmetricExtension U W R)
    F (U a,W a) = (U a,0) ∧ F (0,R.adjoint b) = (0,R.adjoint b) := by
  constructor
  · change (U a, W a - resetSymmetricExtension U W R (U a)) = (U a,0)
    rw [resetSymmetricExtension_apply U W R hR his, sub_self]
  · change ((0 : E), R.adjoint b - resetSymmetricExtension U W R 0) = (0,R.adjoint b)
    rw [map_zero, sub_zero]

/-- The split into an operated configuration span and the exact nullspace
of the dual coordinates. -/
def resetConfigurationSplit (U : A →L[ℝ] E) (R : E →L[ℝ] A)
    (hR : R.comp U = ContinuousLinearMap.id ℝ A) :
    E ≃L[ℝ] A × LinearMap.ker R.toLinearMap := by
  have h (a : A) : R (U a) = a := DFunLike.congr_fun hR a
  let V : E →L[ℝ] LinearMap.ker R.toLinearMap :=
    (ContinuousLinearMap.id ℝ E - U.comp R).codRestrict (LinearMap.ker R.toLinearMap)
      (fun x => by
        change R (x-U (R x)) = 0
        rw [map_sub, h, sub_self])
  let B := R.prod V
  let C := U.coprod (LinearMap.ker R.toLinearMap).subtypeL
  have hL (x : E) : C (B x) = x := by
    change U (R x) + (x - U (R x)) = x
    abel
  have hRt (z : A × LinearMap.ker R.toLinearMap) : B (C z) = z := by
    have hz : R z.2 = 0 := z.2.property
    have hr : R (U z.1 + (z.2 : E)) = z.1 := by rw [map_add, h, hz, add_zero]
    refine Prod.ext hr (Subtype.ext ?_)
    change U z.1 + (z.2 : E) - U (R (U z.1 + (z.2 : E))) = z.2
    rw [hr]
    abel
  exact
    { toFun := B
      invFun := C
      left_inv := hL
      right_inv := hRt
      map_add' := B.map_add
      map_smul' := B.map_smul
      continuous_toFun := B.continuous
      continuous_invFun := C.continuous }

omit [CompleteSpace E] [CompleteSpace A] in
theorem resetConfigurationSplit_operated (U : A →L[ℝ] E) (R : E →L[ℝ] A)
    (hR : R.comp U = ContinuousLinearMap.id ℝ A) (a : A) :
    resetConfigurationSplit U R hR (U a) = (a,0) := by
  have h : R (U a) = a := DFunLike.congr_fun hR a
  refine Prod.ext h (Subtype.ext ?_)
  change U a - U (R (U a)) = 0
  rw [h, sub_self]

/-- The dual momentum read has zero spectator component on the whole
inverse configuration chart. -/
theorem resetConfigurationSplit_momentum (U : A →L[ℝ] E) (R : E →L[ℝ] A)
    (hR : R.comp U = ContinuousLinearMap.id ℝ A)
    (z : A × LinearMap.ker R.toLinearMap) (b : A) :
    ⟪R.adjoint b, (resetConfigurationSplit U R hR).symm z⟫_ℝ = ⟪b,z.1⟫_ℝ := by
  rw [R.adjoint_inner_left]
  exact congrArg (fun a : A => ⟪b,a⟫_ℝ)
    (congrArg Prod.fst ((resetConfigurationSplit U R hR).apply_symm_apply z))

end QG.Scalar.Laboratory
