import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance

/-! Equivariance of the occupied completion follows from the block transfers
and the physical successor chains. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.MovingEquivariance

open private adjoint_intertwines_of_inner adjoint_intertwines_of_selfAdjoint
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
open private lowNumber_vacuum from QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels
open private transfer old_eq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation
open private level_id level_apply_ne from QG.Scalar.BlackHoles.Binding.Vacancies.Shift

variable {H : Hilbert} {A B : ShiftLevels H ℕ} (L : MovingHead.Transfer A B)

/-- The two full ranges carry the same action through the actual transfer,
including conjugate-linear actions and the measurable momentum cuts. -/
def BlockIntertwining (T : H.E → H.E) : Prop :=
  ∀ j (u v : MovingHead.source A j), v.val = T u.val → (L j v).val = T (L j u).val

theorem head_intertwines (T : H.E →+ H.E) (hT : Continuous T) (hA : A.LocalIntertwining T)
    (hL : BlockIntertwining L T) :
    Function.Commute (MovingHead.head A B L) T := by
  intro v
  apply (MovingHead.head_sum A B L (T v)).unique
  refine (((MovingHead.head_sum A B L v).map T hT).congr_fun fun j => ?_)
  exact hL j ⟨A.level 0 j v, ⟨v, rfl⟩⟩ ⟨A.level 0 j (T v), ⟨T v, rfl⟩⟩
    (hA 0 j v).1

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {P Q : ℕ → Op x.H} {lower : ℕ → ℝ}
  (D : MovingPhysicalInstallation.Data p P Q lower)

/-- Intertwining on the named physical ranges, expressed without transporting
the input through an equality of projections. -/
def PhysicalIntertwining (T : x.H.E → x.H.E) : Prop :=
  ∀ j (u v : (P j).range), v.val = T u.val → (D.block j v).val = T (D.block j u).val

private def physicalSource (j : ℕ) (u : MovingHead.source D.old j) : (P j).range :=
  ⟨u.val, by
    have hu := u.property
    change u.val ∈ (D.old.level 0 j).range at hu
    rwa [old_eq D j] at hu⟩

private theorem transfer_coe (j : ℕ) (u : MovingHead.source D.old j) :
    ((transfer D) j u).val = (D.block j (physicalSource D j u)).val := by
  unfold transfer
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_ofEq_apply]
  congr 2

private theorem block_intertwines {T : x.H.E → x.H.E} (h : PhysicalIntertwining D T) :
    BlockIntertwining (transfer D) T := by
  intro j u v huv
  rw [transfer_coe, transfer_coe]
  exact h j (physicalSource D j u) (physicalSource D j v) huv

/-- On the full physical old block the completed unitary acts exactly by
the prescribed transfer, including any chosen admissible encoded columns. -/
theorem unitary_apply_block (j : ℕ) (u : (P j).range) :
    MovingCompletion.unitary D.completion u.val = (D.block j u).val := by
  let u' : MovingHead.source D.old j :=
    LinearIsometryEquiv.ofEq _ _ (congrArg (fun a : Op x.H => a.range) (old_eq D j).symm) u
  have hu : u'.val = u.val := rfl
  have hi : D.image u.val = u.val := by
    apply (D.completion.oldSum u.val).unique
    have hs := hasSum_single (f := fun k => D.old.level 0 k u.val) j fun k hk =>
      level_apply_ne D.old (show ((0, k) : ℕ × ℕ) ≠ (0, j) from
        fun e => hk (congrArg Prod.snd e)) u'
    rwa [show D.old.level 0 j u.val = u.val from level_id D.old (0, j) u'.property] at hs
  have hh := DFunLike.congr_fun (MovingCompletion.unitary_image D.completion) u.val
  change MovingCompletion.unitary D.completion (D.image u.val) =
    MovingHead.head D.old D.late (transfer D) u.val at hh
  rw [hi, ← hu, MovingHead.head_apply_block, transfer_coe] at hh
  have he : physicalSource D j u' = u := Subtype.ext hu
  rw [he] at hh
  exact hh

/-- Equivariance requirements on each full, exact old-to-late block. -/
structure BlockActions : Prop where
  momentum : ∀ E : Set Space3, MeasurableSet E →
    PhysicalIntertwining D (x.F.charge.P (Prod.snd ⁻¹' E))
  sign : PhysicalIntertwining D x.θ.boundary.symmetry.sign
  mate : PhysicalIntertwining D x.θ.boundary.symmetry.mate
  rotation : ∀ R : Lorentz, R.L (1, 0) = (1, 0) → PhysicalIntertwining D (x.F.boost R)

private theorem old_actions : D.old.PhysicalIntertwining :=
  MovingPhysicalLevels.physicalIntertwining p .old lower D.oldHeads D.oldApart

private theorem late_actions : D.late.PhysicalIntertwining :=
  MovingPhysicalLevels.physicalIntertwining p .late lower D.lateHeads D.lateApart

/-- Each measurable spatial charge event commutes with the completed
occupied map on the whole boundary space. -/
theorem momentum (h : BlockActions D) (E : Set Space3) (hE : MeasurableSet E) :
    Function.Commute (MovingCompletion.unitary D.completion) (x.F.charge.P (Prod.snd ⁻¹' E)) := by
  let K := x.F.charge.P (Prod.snd ⁻¹' E)
  let T := K.toLinearMap.toAddMonoidHom
  have hK : IsSelfAdjoint K := x.F.charge.symm _ (measurable_snd hE)
  have hOld := (old_actions D).momentum E hE
  have hLate := (late_actions D).momentum E hE
  exact BindingCompletion.unitary_intertwines (MovingCompletion.completion D.completion) T
    (head_intertwines (transfer D) T K.continuous hOld (block_intertwines D (h.momentum E hE)))
    (adjoint_intertwines_of_selfAdjoint D.old.shift.toContinuousLinearMap K hK
      (D.old.shift_intertwines T K.continuous hOld))
    (D.late.shift_intertwines T K.continuous hLate)

private theorem isometric_action (T : x.H.E →+ x.H.E) (hT : Continuous T) (φ : ℂ → ℂ)
    (onto : Function.Surjective T) (inner : ∀ v w, ⟪T v, T w⟫_ℂ = φ ⟪v, w⟫_ℂ)
    (head : PhysicalIntertwining D T) (old : D.old.LocalIntertwining T)
    (late : D.late.LocalIntertwining T) :
    Function.Commute (MovingCompletion.unitary D.completion) T :=
  BindingCompletion.unitary_intertwines (MovingCompletion.completion D.completion) T
    (head_intertwines (transfer D) T hT old (block_intertwines D head))
    (adjoint_intertwines_of_inner D.old.shift.toContinuousLinearMap T φ onto inner
      (D.old.shift_intertwines T hT old))
    (D.late.shift_intertwines T hT late)

/-- The occupied factor has all the canonical symmetries when the
exact physical block transfers intertwine the corresponding actions. -/
theorem equivariant (h : BlockActions D) :
    x.θ.boundary.symmetry.equivariant (MovingCompletion.unitary D.completion) := by
  let M := x.θ.boundary.symmetry
  have hv := (D.unitary_fixes_lowNumber x.F.o).1
  rw [lowNumber_vacuum] at hv
  refine ⟨hv, ?_, ?_, BindingEquivariance.spatial_character_of_events x.F _ (momentum D h), ?_⟩
  · exact isometric_action D M.sign.toLinearEquiv.toLinearMap.toAddMonoidHom M.sign.continuous id
      M.sign.surjective M.sign.inner_map_map h.sign (old_actions D).sign (late_actions D).sign
  · let T := RowMate.mateOp M
    exact isometric_action D T.toLinearMap.toAddMonoidHom T.continuous conj
      M.involutive.surjective M.anti h.mate (old_actions D).mate (late_actions D).mate
  · intro R hR
    let T := x.F.boost R
    exact isometric_action D T.toLinearEquiv.toLinearMap.toAddMonoidHom T.continuous id
      T.surjective T.inner_map_map (h.rotation R hR) ((old_actions D).rotation R hR)
      ((late_actions D).rotation R hR)

end QG.Scalar.Binding.MovingEquivariance
