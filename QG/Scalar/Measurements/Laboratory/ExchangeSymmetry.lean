import QG.Scalar.Measurements.Laboratory.Exchange
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalInsert
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingEquivariance
import QG.Canonical.CellFrame

/-! The matched-vector exchange preserves the ambient spatial symmetries. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.BH
open QG.Scalar.Binding.BindingPhysicalInsert (PlansAtRadius embedding)
open QG.Scalar.Binding.BindingPhysicalSource (SourceAtRadius commute_apply)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type}
  (P : ι → PlansAtRadius 2) (Q : ι → SourceAtRadius (x := x) 2)

/-- Each generator of the difference space uses one source and its own
physical copy. -/
def differences : Set x.H.E :=
  {z | ∃ i, ∃ v : (Q i).space, z = v.val - embedding (P i) (Q i) v}

private theorem differences_maps (A : x.H.E →+ x.H.E)
    (hA : ∀ i, MapsTo A ((Q i).space : Set x.H.E) (Q i).space)
    (hInsert : ∀ i (v : (Q i).space), A (embedding (P i) (Q i) v) =
      embedding (P i) (Q i) ⟨A v.val, hA i v.property⟩) :
    MapsTo A (differences P Q) (differences P Q) := by
  rintro _ ⟨i, v, rfl⟩
  exact ⟨i, ⟨A v.val, hA i v.property⟩, by rw [map_sub, hInsert]⟩

private theorem exchange_commute_unitary (U : Unitary x.H x.H)
    (h : ∀ i, ∃ T : Op x.H, (Q i).space = T.range ∧ Function.Commute T U)
    (hU : ∀ i, MapsTo U ((Q i).space : Set x.H.E) (Q i).space)
    (hInsert : ∀ i (v : (Q i).space), U (embedding (P i) (Q i) v) =
      embedding (P i) (Q i) ⟨U v.val, hU i v.property⟩) :
    Function.Commute (exchange (differences P Q)) U := by
  have hForward : MapsTo U (differences P Q) (differences P Q) :=
    differences_maps P Q U.toLinearEquiv.toLinearMap.toAddMonoidHom hU hInsert
  have hInverse : MapsTo U.symm (differences P Q) (differences P Q) := by
    rintro _ ⟨i, v, rfl⟩
    obtain ⟨T, hRange, hCommute⟩ := h i
    have hMember : U.symm v.val ∈ (Q i).space := by
      have hv : v.val ∈ T.range := hRange ▸ v.property
      obtain ⟨w, hw⟩ := hv
      apply Eq.mpr (congrArg (fun S : Submodule ℂ x.H.E => U.symm v.val ∈ S) hRange)
      refine ⟨U.symm w, U.injective ?_⟩
      change U (T (U.symm w)) = U (U.symm v.val)
      rw [← hCommute (U.symm w), U.apply_symm_apply, U.apply_symm_apply]
      exact hw
    let u : (Q i).space := ⟨U.symm v.val, hMember⟩
    have hApply : (⟨U u.val, hU i u.property⟩ : (Q i).space) = v :=
      Subtype.ext (U.apply_symm_apply v.val)
    refine ⟨i, u, U.injective ?_⟩
    rw [U.apply_symm_apply, map_sub, hInsert, hApply]
    exact congrArg (fun z => z - embedding (P i) (Q i) v) (U.apply_symm_apply v.val).symm
  refine exchange_commute _ U U.symm (map_add U) ?_ hForward hInverse
  intro u v
  rw [← U.inner_map_map u (U.symm v), U.apply_symm_apply]

private theorem exchange_commute_momentum (E : Set Space3) (hE : MeasurableSet E) :
    Function.Commute (exchange (differences P Q)) (x.F.charge.P (Prod.snd ⁻¹' E)) := by
  let W := (fun z : Space3 => (c.hbar / c.length) • z) ⁻¹' E
  have hW : MeasurableSet W :=
    ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hE
  have hCut : QG.Scalar.Binding.RowMomentum.cut x W = x.F.charge.P (Prod.snd ⁻¹' E) :=
    QG.Scalar.Binding.BindingFirstCopies.momentum_cut_eq x E
  let A := QG.Scalar.Binding.RowMomentum.cut x W
  have hSelf : IsSelfAdjoint A := by
    change IsSelfAdjoint (QG.Scalar.Binding.RowMomentum.cut x W)
    rw [hCut]
    exact x.F.charge.symm _ (measurable_snd hE)
  have hMaps : MapsTo A (differences P Q) (differences P Q) :=
    differences_maps P Q A.toLinearMap.toAddMonoidHom (fun i => (Q i).momentum W hW)
      (fun i => QG.Scalar.Binding.BindingPhysicalInsert.momentum (P i) (Q i) hW)
  rw [← hCut]
  refine exchange_commute _ A A (map_add A) ?_ hMaps hMaps
  intro u v
  rw [← A.adjoint_inner_right, hSelf.adjoint_eq]

/-- A common exchange of the original and inserted vectors is equivariant
when their source ranges carry the ambient actions. -/
theorem exchange_symmetry
    (h : ∀ i, ∃ T : Op x.H, (Q i).space = T.range ∧ Canonical.CellFrame.spatiallyEquivariant x T)
    (hv : ∀ d ∈ differences P Q, ⟪d, x.F.o⟫_ℂ = 0) :
    x.θ.boundary.symmetry.equivariant (exchange (differences P Q)) := by
  let M := x.θ.boundary.symmetry
  refine ⟨exchange_fixes _ hv, ?_, ?_,
    QG.Scalar.Binding.BindingEquivariance.spatial_character_of_events x.F _ (exchange_commute_momentum P Q), ?_⟩
  · apply exchange_commute_unitary P Q M.sign _ (fun i => (Q i).sign)
      (fun i => QG.Scalar.Binding.BindingPhysicalInsert.sign (P i) (Q i))
    intro i
    obtain ⟨T, hRange, hT⟩ := h i
    exact ⟨T, hRange, commute_apply hT.2.2.1⟩
  · let A := QG.Scalar.Binding.RowMate.mateOp M
    have hMaps : MapsTo M.mate (differences P Q) (differences P Q) :=
      differences_maps P Q A.toLinearMap.toAddMonoidHom (fun i => (Q i).mate)
        (fun i => QG.Scalar.Binding.BindingPhysicalInsert.mate (P i) (Q i))
    refine exchange_commute _ M.mate M.mate (map_add A) ?_ hMaps hMaps
    intro u v
    have hInner := M.anti u (M.mate v)
    rw [M.involutive v] at hInner
    rw [hInner]
    exact star_eq_zero
  · intro L hL
    apply exchange_commute_unitary P Q (x.F.boost L) _ (fun i => (Q i).rotation L hL)
      (fun i => QG.Scalar.Binding.BindingPhysicalInsert.rotation (P i) (Q i) L hL)
    intro i
    obtain ⟨T, hRange, hT⟩ := h i
    exact ⟨T, hRange, commute_apply (hT.2.1 L hL)⟩

end QG.Scalar.Measurements.Laboratory
