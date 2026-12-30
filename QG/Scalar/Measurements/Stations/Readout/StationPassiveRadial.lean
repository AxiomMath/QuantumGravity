import QG.Canonical.StationRows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The transpose of the installed radial mixing on precisely the selected ports. -/

noncomputable section
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {k : Scale N}

abbrev StationPassivePorts (A : Layout k) (Q : Mask) := {i : A.Ports // A.inMask Q i}

private abbrev PassiveFibre (k : Scale N) (Q : Mask) :=
  Fin k.cols × Fin k.s × {d : Fin 5 // d ∈ Q}

private def passiveRadialIndex (A : Layout k) (Q : Mask) :
    StationPassivePorts A Q ≃ Fin A.rows × PassiveFibre k Q where
  toFun i := (i.val.1.1, i.val.1.2, i.val.2.1, ⟨i.val.2.2, i.property⟩)
  invFun i := ⟨((i.1, i.2.1), i.2.2.1, i.2.2.2.val), i.2.2.2.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def passiveBlocks {α β : Type} (R : β → Matrix α α ℝ) :
    Matrix (α × β) (α × β) ℝ :=
  fun i j => if i.2 = j.2 then R j.2 i.1 j.1 else 0

private theorem passiveBlocks_orthogonal {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : β → Matrix α α ℝ) (hR : ∀ j, (R j)ᵀ * R j = 1) :
    (passiveBlocks R)ᵀ * passiveBlocks R = 1 := by
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨a',b'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, passiveBlocks, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq]
  have hs (r : α) :
      (∑ j : β, (if j = b then R b r a else 0) * (if j = b' then R b' r a' else 0)) =
        R b r a * (if b = b' then R b' r a' else 0) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hs]
  by_cases hb : b = b'
  · subst b'
    have h := congrArg (fun M : Matrix α α ℝ => M a a') (hR b)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, and_true, ite_true] using h
  · simp [hb]

def stationUnmixMatrix (A : Layout k) (Q : Mask) :
    Matrix (StationPassivePorts A Q) (StationPassivePorts A Q) ℝ :=
  fun i j => A.unmixCoeff Q i.val j.val

/-- The selected matrix is the direct sum of radial transpose matrices,
one per angular column, band and selected disk. -/
theorem stationUnmixMatrix_orthogonal (A : Layout k) (Q : Mask) :
    (stationUnmixMatrix A Q)ᵀ * stationUnmixMatrix A Q = 1 := by
  let e := passiveRadialIndex A Q
  let R (p : PassiveFibre k Q) := (A.mixing p.2.1 p.2.2.val)ᵀ
  let M := passiveBlocks R
  have hM : Mᵀ * M = 1 := by
    apply passiveBlocks_orthogonal R
    intro p
    simpa only [R, Matrix.transpose_transpose] using
      mul_eq_one_comm.mp (A.orthogonal p.2.1 p.2.2.val)
  have he : stationUnmixMatrix A Q = M.submatrix e e := by
    apply Matrix.ext
    intro i j
    have hi : i.val.2.2 ∈ Q := i.property
    simp only [stationUnmixMatrix, Matrix.submatrix_apply, M, passiveBlocks, Layout.unmixCoeff,
      hi, ite_true, e, passiveRadialIndex, Equiv.coe_fn_mk,
      Prod.mk.injEq, Subtype.mk.injEq, R, Matrix.transpose_apply]
    by_cases h : i.val.1.2 = j.val.1.2 ∧ i.val.2 = j.val.2
    · simp [h]
    · have hFibre : ¬(i.val.1.2 = j.val.1.2 ∧ i.val.2.1 = j.val.2.1 ∧ i.val.2.2 = j.val.2.2) :=
        fun hp => h ⟨hp.1, Prod.ext hp.2.1 hp.2.2⟩
      simp [h, hFibre]
  rw [he]
  change Mᵀ.submatrix e e * M.submatrix e e = 1
  rw [Matrix.submatrix_mul_equiv, hM, Matrix.submatrix_one_equiv]

theorem stationUnmixCoeff_unselected_row (A : Layout k) (Q : Mask) (i j : A.Ports)
    (hi : ¬ A.inMask Q i) :
    A.unmixCoeff Q i j = if i = j then 1 else 0 := by
  exact ite_eq_right (show i.2.2 ∉ Q from hi)

theorem stationUnmixCoeff_unselected_col (A : Layout k) (Q : Mask) (i j : A.Ports)
    (hj : ¬ A.inMask Q j) :
    A.unmixCoeff Q i j = if i = j then 1 else 0 := by
  by_cases hi : A.inMask Q i
  · have h : ¬(i.1.2 = j.1.2 ∧ i.2 = j.2) := by
      intro hp
      apply hj
      change j.2.2 ∈ Q
      rw [← congrArg Prod.snd hp.2]
      exact hi
    have hij : i ≠ j := fun he => hj (he ▸ hi)
    rw [Layout.unmixCoeff, ite_eq_left (show i.2.2 ∈ Q from hi), ite_eq_right h, ite_eq_right hij]
  · exact stationUnmixCoeff_unselected_row A Q i j hi

end QG.Scalar.Measurements.Stations
