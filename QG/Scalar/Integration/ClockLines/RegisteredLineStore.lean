import QG.Scalar.Integration.Placement.RegisteredClockBlocks

/-! The store for the unused part of the original joined clock block. -/

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

/-- Use the closed range of the left-leg projection as the unused store. -/
theorem exists_line_store (Z : RegisteredClockBlocks) (j : ℕ)
    (N : Op completedHilbert) (hN : IsStarProjection N) :
    ∃ (K : Hilbert) (store : Between (Z.H j) K),
      Function.Surjective store ∧
        (∀ v, ‖store v‖ = ‖(Z.join j).left.pull N v‖) ∧
        (∀ u a v b, ⟪store ((Z.join j).pair u a), store ((Z.join j).pair v b)⟫_ℂ =
          ⟪N u, N v⟫_ℂ * ⟪a, b⟫_ℂ) := by
  let P := (Z.join j).left.pull N
  have hP : IsIdempotentElem P := by
    change P * P = P
    apply ContinuousLinearMap.ext_on (Z.join j).full
    rintro _ ⟨u, a, rfl⟩
    change P (P ((Z.join j).pair u a)) = P ((Z.join j).pair u a)
    simp only [P, (Z.join j).first]
    rw [show N (N u) = N u from DFunLike.congr_fun hN.isIdempotentElem u]
  let _ : CompleteSpace P.range := hP.isClosed_range.completeSpace_coe
  let K : Hilbert := { E := P.range }
  let store : Between (Z.H j) K := P.rangeRestrict
  refine ⟨K, store, P.toLinearMap.surjective_rangeRestrict, fun _ => rfl, ?_⟩
  intro u a v b
  change ⟪P ((Z.join j).pair u a), P ((Z.join j).pair v b)⟫_ℂ =
    ⟪N u, N v⟫_ℂ * ⟪a, b⟫_ℂ
  simp only [P, (Z.join j).first, (Z.join j).inner]

end QG.Scalar.Integration.RegisteredClockBlocks
