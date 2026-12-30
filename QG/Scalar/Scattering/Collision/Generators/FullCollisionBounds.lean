import QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCoreIntegrability

/-! Join the absolute integrability and count estimates in the full law. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData)

theorem prescribedBlock_true_liftIntegrable (hratio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2)
    (hOrd : CollisionLiftIntegrable p (higherOrdinaryBlock A c univ)) :
    CollisionLiftIntegrable p (prescribedBlock A c true) :=
  collisionLiftIntegrable_congr_active (prescribedBlock_true_eq_pair_and_marks_add_ordinary A c)
    (collisionLiftIntegrable_add (adjustedPairAndMarks_liftIntegrable p A hratio hRs) hOrd)

theorem prescribedBlock_true_collisionCoreElement_add (hratio : A.ratio = ratio)
    (hRs : A.Rs ≤ 1/2) (hOrd : CollisionLiftIntegrable p (higherOrdinaryBlock A c univ))
    (u v : collisionCoreSubmodule x) :
    collisionCoreElement p (prescribedBlock A c true) u v =
      collisionCoreElement p (adjustedPairAndMarksBlock A c) u v +
        collisionCoreElement p (higherOrdinaryBlock A c univ) u v :=
  (collisionCoreElement_congr_active (prescribedBlock_true_eq_pair_and_marks_add_ordinary A c) u v).trans
    (collisionCoreElement_add_blocks (adjustedPairAndMarks_liftIntegrable p A hratio hRs) hOrd u v)

/-- A uniform bound for the finite ordinary lift passes to its core form
without any occupation factor. -/
theorem higherOrdinaryBlock_collisionCoreElement_le {S : Set ℕ} {D C : ℝ}
    (hOrd : ∀ N u v, boundedEnergy x D u → boundedEnergy x D v →
      ‖liftElement p (higherOrdinaryBlock A c S) N u v‖ ≤ C * ‖u‖ * ‖v‖)
    (u v : collisionCoreSubmodule x) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) :
    ‖collisionCoreElement p (higherOrdinaryBlock A c S) u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  hOrd _ _ _ hu hv

/-- The separate ordinary estimate and the pair and mark count estimate
give a count estimate for the exact full law. -/
theorem prescribedBlock_true_count_bound (hratio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2)
    (hOrdI : CollisionLiftIntegrable p (higherOrdinaryBlock A c univ))
    (hOrd : ∀ D ≥ 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N u v, boundedEnergy x D u → boundedEnergy x D v →
        ‖liftElement p (higherOrdinaryBlock A c univ) N u v‖ ≤ C * ‖u‖ * ‖v‖) :
    CollisionLiftCountBound p (prescribedBlock A c true) := by
  intro D
  let E := max D 0
  obtain ⟨K, hK, hPair⟩ := adjustedPairAndMarks_count_bound p A hratio hRs E
  obtain ⟨C, hC, hOrdE⟩ := hOrd E (le_max_right _ _)
  have hOrdBound : CollisionLiftBoundAt p (higherOrdinaryBlock A c univ) E C := by
    intro N u v hu hv _
    refine (higherOrdinaryBlock_collisionCoreElement_le p A hOrdE u v hu hv).trans ?_
    have hN : 1 ≤ (N : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
    calc
      C * ‖u‖ * ‖v‖ = C * 1 * ‖u‖ * ‖v‖ := by rw [mul_one]
      _ ≤ C * ((N : ℝ)+1) * ‖u‖ * ‖v‖ := by gcongr
  have hFull := collisionLiftBoundAt_add (adjustedPairAndMarks_liftIntegrable p A hratio hRs)
    hOrdI hPair hOrdBound
  refine ⟨K+C, add_nonneg hK hC, ?_⟩
  intro N u v hu hv hN
  have henergy (w : x.H.E) (hw : boundedEnergy x D w) : boundedEnergy x E w :=
    (boundedEnergy_iff E w).mpr fun n =>
      ((boundedEnergy_iff D w).mp hw n).mono fun _ hz h => hz ((le_max_left D 0).trans_lt h)
  rw [collisionCoreElement_congr_active (prescribedBlock_true_eq_pair_and_marks_add_ordinary A c)]
  exact hFull N u v (henergy u hu) (henergy v hv) hN

end QG.Scalar.Scattering
