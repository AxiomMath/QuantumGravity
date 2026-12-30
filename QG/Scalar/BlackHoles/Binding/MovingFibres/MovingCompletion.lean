import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletion

/-! Complete the prescribed old-to-late map with the two unilateral
chains. The head projections are specified before the ambient unitary. -/

noncomputable section

open QG.ScalarModel ContinuousLinearMap

namespace QG.Scalar.Binding.MovingCompletion

variable {H : Hilbert}

/-- The partial isometry from the full old image to the full late range,
with the two physical chain resolutions. -/
structure Data (H : Hilbert) where
  image : Op H
  project : IsStarProjection image
  head : Op H
  headNorm : ∀ v, ‖head v‖ = ‖image v‖
  old : ShiftLevels H ℕ
  late : ShiftLevels H ℕ
  oldSum : ∀ v, HasSum (fun j => old.level 0 j v) (image v)
  lateSum : ∀ v, HasSum (fun j => late.level 0 j v) ((head * head.adjoint) v)
  onBlock : ∀ j, late.level 0 j * head = head * old.level 0 j

variable (D : Data H)

def completion : BindingCompletion.Data H :=
  BindingCompletion.ofShifts D.image D.head D.project D.headNorm
    D.old D.late D.oldSum D.lateSum

/-- The occupied map on the full ambient Hilbert space. -/
def unitary : Unitary H H := BindingCompletion.unitary (completion D)

theorem unitary_image : unitaryOp (unitary D) * D.image = D.head := by
  rw [unitary, BindingCompletion.unitaryOp_eq]
  exact BindingCompletion.operator_fixed (completion D)

theorem orbit (v : H.E) :
    unitary D v =
      unitary D (D.image v) + D.late.shift (D.old.shift.toContinuousLinearMap.adjoint v) :=
  (BindingCompletion.completion (completion D)).2.2 v

private theorem mul_head_of_sum (v : H.E) :
    HasSum (fun j => D.late.level 0 j v) (unitary D (D.image ((unitary D).symm v))) := by
  have h := BindingCompletion.target_projector (completion D)
  change pullOp (unitary D).symm D.image = D.head * D.head.adjoint at h
  have hs := D.lateSum v
  rw [← h] at hs
  simpa only [pullOp, LinearIsometryEquiv.symm_symm, mul_apply_eq_comp,
    Function.comp_apply, unitaryOp, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap] using hs

private theorem below (A : ShiftLevels H ℕ) (P : Op H)
    (hP : ∀ v, HasSum (fun j => A.level 0 j v) (P v)) (j : ℕ) :
    A.level 0 j * P = A.level 0 j := by
  ext v
  change A.level 0 j (P v) = A.level 0 j v
  apply ((hP v).mapL (A.level 0 j)).unique
  have h := hasSum_single (f := fun k => A.level 0 j (A.level 0 k v)) j (by
    intro k hkj
    exact DFunLike.congr_fun (A.apart (show ((0, j) : ℕ × ℕ) ≠ (0, k) from
      fun e => hkj (congrArg Prod.snd e).symm)) v)
  rwa [show A.level 0 j (A.level 0 j v) = A.level 0 j v from
    DFunLike.congr_fun (A.projection 0 j).2 v] at h

/-- Each old level-zero projection is precisely the pullback of the
corresponding full late block. -/
theorem old_head (j : ℕ) : pullOp (unitary D) (D.late.level 0 j) = D.old.level 0 j := by
  let U := unitaryOp (unitary D)
  let T := unitaryOp (unitary D).symm
  let Q := D.late.level 0 j
  let P := D.old.level 0 j
  have hQT : Q * (U * D.image * T) = Q := by
    apply below D.late _ (fun v => ?_) j
    exact mul_head_of_sum D v
  have hTU : T * U = 1 := by
    ext v
    exact (unitary D).symm_apply_apply v
  have hUT : T * (U * D.image) = D.image := by rw [← mul_assoc, hTU, one_mul]
  have hP : P * D.image = P := below D.old D.image D.oldSum j
  have hP' : D.image * P = P := by
    have hstar : star P = P := (D.old.projection 0 j).1.star_eq
    simpa only [star_mul, D.project.isSelfAdjoint.star_eq, hstar] using congrArg star hP
  have hQU : Q * U = Q * D.head := by
    calc
      Q * U = (Q * (U * D.image * T)) * U := by rw [hQT]
      _ = Q * (U * D.image) := by rw [mul_assoc Q, mul_assoc (U * D.image), hTU, mul_one]
      _ = Q * D.head := by rw [unitary_image]
  change T * Q * U = P
  calc
    _ = T * (Q * D.head) := by rw [mul_assoc, hQU]
    _ = T * (D.head * P) := by rw [D.onBlock]
    _ = D.image * P := by rw [← unitary_image, ← mul_assoc T, hUT]
    _ = P := hP'

/-- Both chains retain their prescribed complements. -/
theorem fixes_outside {v : H.E}
    (hOld : ∀ k j, D.old.level k j v = 0) (hLate : ∀ k j, D.late.level k j v = 0) :
    unitary D v = v := by
  have hi : D.image v = 0 := by
    apply (D.oldSum v).unique
    simpa only [hOld] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : H.E)) 0)
  rw [orbit, hi, map_zero, zero_add]
  rw [D.old.adjoint_identityOutside v hOld, D.late.shift_identityOutside v hLate]

end QG.Scalar.Binding.MovingCompletion
