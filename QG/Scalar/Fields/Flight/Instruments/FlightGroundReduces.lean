import QG.Scalar.Fields.Operators.PlaneVacuum

/-! The commutant of the finite-plane Weyl action reduces its ground space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel
open private packet packet_int from QG.Scalar.Fields.Operators.PlaneVacuum

set_option autoImplicit false

theorem flight_ground_reduces {H : Hilbert} {n : ℕ} (A : PlaneAction H n)
    (B : Op H) (hB : ∀ z, Commute B (unitaryOp (A.W z))) :
    let E := A.includeGround.toContinuousLinearMap
    Commute B (E.comp E.adjoint) := by
  let E := A.includeGround.toContinuousLinearMap
  let : CompleteSpace A.ground := A.ground_closed.completeSpace_coe
  have hProjection : E.comp E.adjoint = A.ground.starProjection := by
    change A.ground.subtypeL.comp A.ground.subtypeL.adjoint = _
    rw [A.ground.adjoint_subtypeL, Submodule.starProjection]
  have hWAdj (z : Approximation.PhaseSpace n) :
      star (unitaryOp (A.W z)) = unitaryOp (A.W (-z)) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact A.undo z y x
  have hBAdj (z : Approximation.PhaseSpace n) : Commute B.adjoint (unitaryOp (A.W z)) := by
    have hAdj := congrArg star (hB (-z)).symm.eq
    change B.adjoint * unitaryOp (A.W z) = unitaryOp (A.W z) * B.adjoint
    simpa only [star_mul, hWAdj, neg_neg, ContinuousLinearMap.star_eq_adjoint B] using hAdj
  have hPreserves (T : Op H) (hT : ∀ z, Commute T (unitaryOp (A.W z))) :
      MapsTo T (A.ground : Set H.E) A.ground := by
    have hRange : MapsTo T (LinearMap.range A.average : Set H.E) (LinearMap.range A.average) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨T x, ?_⟩
      change (∫ z, packet A (T x) z) = T (∫ z, packet A x z)
      rw [← T.integral_comp_comm (packet_int A x)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [packet, map_smul]
      exact congrArg ((Approximation.weightG 1 z : ℂ) • ·) (DFunLike.congr_fun (hT z).symm.eq x)
    exact hRange.closure T.continuous
  change Commute B (E.comp E.adjoint)
  rw [hProjection]
  change B * A.ground.starProjection = A.ground.starProjection * B
  apply ContinuousLinearMap.ext
  intro x
  change B (A.ground.starProjection x) = A.ground.starProjection (B x)
  symm
  apply A.ground.eq_starProjection_of_mem_orthogonal
  · exact hPreserves B hB (A.ground.starProjection_apply_mem x)
  · rw [← map_sub]
    apply (A.ground.mem_orthogonal _).mpr
    intro y hy
    rw [← B.adjoint_inner_left]
    exact (A.ground.mem_orthogonal _).mp (A.ground.sub_starProjection_mem_orthogonal x) _
      (hPreserves B.adjoint hBAdj hy)

end QG.Scalar.Fields
