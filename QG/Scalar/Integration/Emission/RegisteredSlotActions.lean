import QG.Scalar.BlackHoles.Binding.Vacancies.Shift
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation

/-! Physical intertwining from the action on the elementary copy slots. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

/-- A physical action preserves the slots and commutes with the given
copy isometry on their vectors. -/
def slot_action (IZ : Iso x.H x.H) (E : ℕ → ℕ → Set x.H.E)
    (T : x.H.E → x.H.E) : Prop :=
  ∀ d j v, v ∈ E d j → T v ∈ E d j ∧ IZ (T v) = T (IZ v)

private theorem on_slot_span {IZ : Iso x.H x.H} {E : ℕ → ℕ → Set x.H.E}
    {σ : ℂ →+* ℂ} (T : x.H.E →SL[σ] x.H.E) (hT : slot_action IZ E T) (d j : ℕ)
    {v : x.H.E} (hv : v ∈ closure (Submodule.span ℂ (E d j) : Set x.H.E)) :
    T v ∈ closure (Submodule.span ℂ (E d j) : Set x.H.E) ∧ IZ (T v) = T (IZ v) := by
  let K := (Submodule.span ℂ (E d j)).topologicalClosure
  let S : Set x.H.E := {v | T v ∈ K ∧ IZ (T v) = T (IZ v)}
  have hClosed : IsClosed S := (Submodule.isClosed_topologicalClosure _).preimage T.continuous
    |>.inter (isClosed_eq (IZ.continuous.comp T.continuous) (T.continuous.comp IZ.continuous))
  have hSpan : (Submodule.span ℂ (E d j) : Set x.H.E) ⊆ S := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨hm, he⟩ := hT d j u hu
      exact ⟨subset_closure (Submodule.subset_span hm), he⟩
    | zero => exact ⟨by rw [map_zero]; exact K.zero_mem, by simp⟩
    | add u w _ _ hU hW =>
      exact ⟨by simpa only [map_add] using K.add_mem hU.1 hW.1,
        by simp only [map_add, hU.2, hW.2]⟩
    | smul a u _ hU =>
      exact ⟨by simpa only [map_smulₛₗ] using K.smul_mem (σ a) hU.1,
        by rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, hU.2]⟩
  exact closure_minimal hSpan hClosed hv

/-- Slot tests give physical intertwining for the orthogonal level
projections and the original isometric successor at every depth. -/
theorem slot_actions (IZ : Iso x.H x.H) (E : ℕ → ℕ → Set x.H.E) (A : QG.Scalar.Binding.ShiftLevels x.H ℕ)
    (enc : ∀ d j v, A.level d j v = v ↔ v ∈ closure (Submodule.span ℂ (E d j) : Set x.H.E))
    (move : ∀ d j v, A.move d j v = IZ (A.level d j v))
    (vacuum : ∀ d j, A.level d j x.F.o = 0)
    (momentum : ∀ U : Set Space3, MeasurableSet U →
      slot_action IZ E (x.F.charge.P (Prod.snd ⁻¹' U)))
    (sign : slot_action IZ E x.θ.boundary.symmetry.sign)
    (mate : slot_action IZ E x.θ.boundary.symmetry.mate)
    (rotation : ∀ L : Lorentz, L.L (1, 0) = (1, 0) → slot_action IZ E (x.F.boost L)) :
    A.PhysicalIntertwining (x := x) := by
  have levelFix (d j : ℕ) (v : x.H.E) : A.level d j (A.level d j v) = A.level d j v :=
    DFunLike.congr_fun (A.projection d j).2 v
  have onLevel {σ : ℂ →+* ℂ} (T : x.H.E →SL[σ] x.H.E)
      (hT : slot_action IZ E T) (d j : ℕ) (v : x.H.E) (hv : A.level d j v = v) :
      A.level d j (T v) = T v ∧ IZ (T v) = T (IZ v) := by
    obtain ⟨hm, he⟩ := on_slot_span T hT d j ((enc d j v).mp hv)
    exact ⟨(enc d j (T v)).mpr hm, he⟩
  have local_of_commutes {σ : ℂ →+* ℂ} (T : x.H.E →SL[σ] x.H.E)
      (hT : slot_action IZ E T) (commutes : ∀ d j, Function.Commute (A.level d j) T) :
      A.LocalIntertwining T := by
    intro d j v
    refine ⟨commutes d j v, ?_⟩
    rw [move, commutes d j v, move]
    exact (onLevel T hT d j (A.level d j v) (levelFix d j v)).2
  have linear_local (T : Op x.H) (hT : slot_action IZ E T)
      (hAdj : slot_action IZ E T.adjoint) : A.LocalIntertwining T := by
    apply local_of_commutes T hT
    intro d j v
    let Q := A.level d j
    have hQ : star Q = Q := (A.projection d j).1.star_eq
    have hFix (L : Op x.H) (hL : slot_action IZ E L) : Q * (L * Q) = L * Q :=
      ContinuousLinearMap.ext fun u => (onLevel L hL d j (Q u) (levelFix d j u)).1
    have hTstar : star T.adjoint = T := star_star T
    have hBack : (Q * T) * Q = Q * T := by
      simpa only [star_mul, hQ, hTstar] using congrArg star (hFix T.adjoint hAdj)
    exact DFunLike.congr_fun (hBack.symm.trans ((mul_assoc Q T Q).trans (hFix T hT))) v
  refine ⟨vacuum, ?_, ?_, ?_, ?_⟩
  · intro U hU
    let T := x.F.charge.P (Prod.snd ⁻¹' U)
    have hT : IsSelfAdjoint T := x.F.charge.symm _ (measurable_snd hU)
    apply linear_local T (momentum U hU)
    rw [hT.adjoint_eq]
    exact momentum U hU
  · apply linear_local (unitaryOp x.θ.boundary.symmetry.sign) sign
    rw [(QG.Scalar.Binding.RowSign.sign_selfAdjoint x.θ.boundary.symmetry).adjoint_eq]
    exact sign
  · let T := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry
    apply local_of_commutes T mate
    intro d j
    have hQ := A.projection d j
    apply QG.Scalar.Binding.RowMate.projection_commutes x.θ.boundary.symmetry (A.level d j) ⟨hQ.2, hQ.1⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨T (A.level d j u), (onLevel T mate d j (A.level d j u) (levelFix d j u)).1⟩
  · intro L hL
    let T := unitaryOp (x.F.boost L)
    have hAdj : T.adjoint = unitaryOp (x.F.boost (QG.Boson.inverseBoost L)) := by
      rw [show T.adjoint = unitaryOp (x.F.boost L).symm from (x.F.boost L).adjoint_eq_symm]
      exact ContinuousLinearMap.ext (inverse_boost x.F L)
    apply linear_local T (rotation L hL)
    rw [hAdj]
    exact rotation _ (vacancyInverse_rest L hL)

end QG.Scalar.Integration.RegisteredEmission
