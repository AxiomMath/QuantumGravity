import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMeasuredLimit

/-! Adjoints of measured collision rows with both unchanged soft lists. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

private theorem collisionCompLpL_adjoint {X E G : Type*}
    [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (T : E →L[ℂ] G) : (T.compLpL 2 μ).adjoint = T.adjoint.compLpL 2 μ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.adjoint.coeFn_compLpL u, T.coeFn_compLpL v] with z hu hv
  rw [hu, hv, ContinuousLinearMap.adjoint_inner_left]

private theorem collisionFubini_adjoint {E G P Q : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (J : P ≃ₗᵢ[ℂ] E) (K : Q ≃ₗᵢ[ℂ] G) (S : E →L[ℂ] G) :
    (K.symm.toLinearIsometry.toContinuousLinearMap.comp
      (S.comp J.toLinearIsometry.toContinuousLinearMap)).adjoint =
      J.symm.toLinearIsometry.toContinuousLinearMap.comp
        (S.adjoint.comp K.toLinearIsometry.toContinuousLinearMap) := by
  have hJ : J.toLinearIsometry.toContinuousLinearMap.adjoint =
      J.symm.toLinearIsometry.toContinuousLinearMap := J.adjoint_eq_symm
  have hK : K.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      K.toLinearIsometry.toContinuousLinearMap := K.symm.adjoint_eq_symm
  simp only [ContinuousLinearMap.adjoint_comp, hJ, hK, ContinuousLinearMap.comp_assoc]

theorem movingOrderedWait_collisionAnnularLift_adjoint {V : Set Space3} {h r : ℝ}
    {p q a b : ℕ} (hV : MeasurableSet V)
    (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b) (s : ℕ) :
    (movingOrderedWait_collisionAnnularLift hV T s).adjoint =
      movingOrderedWait_collisionAnnularLift hV T.adjoint s := by
  let J := movingOrderedWait_collisionAnnularFubini hV h r s p a
  let K := movingOrderedWait_collisionAnnularFubini hV h r s q b
  simpa only [movingOrderedWait_collisionAnnularLift, J, K, collisionCompLpL_adjoint] using
    collisionFubini_adjoint J K (T.compLpL 2 (collisionAnnularMeasure V s))

theorem movingOrderedWait_collisionInactiveLift_adjoint {V : Set Space3} {h r : ℝ}
    {p q a b : ℕ} (T : CollisionActiveL2 V h r p a →L[ℂ] CollisionActiveL2 V h r q b) (d : ℕ) :
    (movingOrderedWait_collisionInactiveLift T d).adjoint =
      movingOrderedWait_collisionInactiveLift T.adjoint d := by
  let J := movingOrderedWait_collisionSpectatorFubini V h r p a d
  let K := movingOrderedWait_collisionSpectatorFubini V h r q b d
  simpa only [movingOrderedWait_collisionInactiveLift, J, K, collisionCompLpL_adjoint] using
    collisionFubini_adjoint J K (T.compLpL 2 (collisionInactiveMeasure V h r d))

variable {H : Hilbert} {h₀ : ℝ} (F : Fock H h₀) {V : Set Space3} (hV : MeasurableSet V)
  {h r B : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r)

theorem movingOrderedWait_collisionOfActiveRow_adjoint (o i b a l : ℕ)
    (T : CollisionActiveL2 V h r i (l+a) →L[ℂ] CollisionActiveL2 V h r o (l+b))
    (hr : 1 ≤ r) (hB : 0 ≤ B) :
    (movingOrderedWait_collisionOfActiveRow F hV hSoft o i b a l T hr hB).adjoint =
      movingOrderedWait_collisionOfActiveRow F hV hSoft i o a b l T.adjoint hr hB := by
  unfold movingOrderedWait_collisionOfActiveRow
  apply movingOrderedWait_collisionCartesianSum_adjoint
  intro s d
  rw [movingOrderedWait_collisionInactiveLift_adjoint, movingOrderedWait_collisionAnnularLift_adjoint]

/-- On the full Fock space the adjoint of the mixed coefficient uses
the same spectator measures and reverses the two occupation changes. -/
theorem movingOrderedWait_collisionOfMeasuredRow_adjoint (o i b a l : ℕ)
    (T : Lp ℂ 2 (dm (i+(l+a))) →L[ℂ] Lp ℂ 2 (dm (o+(l+b))))
    (hr : 1 ≤ r) (hB : 0 ≤ B) :
    (movingOrderedWait_collisionOfMeasuredRow F hV hSoft o i b a l T hr hB).adjoint =
      movingOrderedWait_collisionOfMeasuredRow F hV hSoft i o a b l T.adjoint hr hB := by
  unfold movingOrderedWait_collisionOfMeasuredRow
  rw [movingOrderedWait_collisionOfActiveRow_adjoint, movingOrderedWait_collisionActiveCompress_adjoint]

end QG.Scalar.Fields
