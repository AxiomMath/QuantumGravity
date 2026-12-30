import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! Reflection of the projection onto the range of a physical cell. -/

noncomputable section

open QG.ScalarModel
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.MovingReserveReflection

open private mateLinear from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
open private space space_complete projector_starProjection from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum

variable {H V W : Hilbert} {ħ : ℝ} {F : Fock H ħ} (T : Symmetries F)
  (I : Iso V H) (J : Iso W H)

/-- Mate transport of both cell images determines the mate transport of the
orthogonal range projection, including vectors off the reserve. -/
theorem reflected (forward : ∀ u, ∃ w, T.mate (I u) = J w)
    (backward : ∀ w, ∃ u, T.mate (J w) = I u) (v : H.E) :
    T.mate (projector I v) = projector J (T.mate v) := by
  let E : Bool → Hilbert := fun b => if b then W else V
  let K : ∀ b : Bool, Iso (E b) H := fun b => by cases b; exact I; exact J
  change T.mate (projector (K false) v) = projector (K true) (T.mate v)
  rw [projector_starProjection K false, projector_starProjection K true]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · obtain ⟨u, hu⟩ := (space K false).starProjection_apply_mem v
    obtain ⟨w, hw⟩ := forward u
    refine ⟨w, ?_⟩
    change J w = T.mate ((space K false).starProjection v)
    change I u = (space K false).starProjection v at hu
    rw [← hw, hu]
  · rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := backward w
    have he : T.mate (I u) = J w := by rw [← hu, T.involutive]
    have hs : T.mate (v - (space K false).starProjection v) =
        T.mate v - T.mate ((space K false).starProjection v) :=
      map_sub (mateLinear T) _ _
    change ⟪T.mate v - T.mate ((space K false).starProjection v), J w⟫_ℂ = 0
    rw [← hs, ← he, T.anti,
      (space K false).starProjection_inner_eq_zero v (I u) (show I u ∈ space K false from ⟨u,rfl⟩),
      map_zero]

end QG.Scalar.Binding.MovingReserveReflection
