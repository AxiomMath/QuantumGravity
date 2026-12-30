import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMomentumLift
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionOrderedMomentum
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianCharge
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionInstall

/-! Spatial momentum conservation for the complete physical mixed
collision, with both unchanged soft lists on their original measures. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.CellRegion Canonical.RadialDelay
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private collisionCartesianCharge collisionCartesianInput_charge_ae
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianCharge
open private collisionActiveMomentum collisionCartesianMomentum collisionCartesianMomentumCut
  collisionCartesianMomentum_measurable from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMomentumCharts
open private collisionIndicator_symmetric collisionAdjoint_intertwines collisionActiveCompress_momentum
  collisionAnnularLift_momentum collisionInactiveLift_momentum
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionMomentumLift
open private collisionScale_ge_one collisionSoftCap_nonneg
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
  {h r B : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r) (hr : 1 ≤ r) (hB : 0 ≤ B)

private theorem collisionCartesianInput_momentum {S : Set Space3} (hS : MeasurableSet S)
    (p b d : ℕ) (v : x.H.E) :
    movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d (x.F.charge.P (Prod.snd ⁻¹' S) v) =
      collisionCartesianMomentumCut c hS (movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d v) := by
  let A := movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d
  let Q := x.F.charge.P (Prod.snd ⁻¹' S)
  apply Lp.ext
  filter_upwards [collisionCartesianInput_charge_ae x hV hSoft p b d (measurable_snd hS) v,
    indicatorL2_ae (hS.preimage (collisionCartesianMomentum_measurable c p b d)) (A v)]
    with z hz hm
  change A (Q v) z = collisionCartesianMomentumCut c hS (A v) z
  rw [hz, collisionCartesianMomentumCut, hm, indicator]
  have he : (collisionCartesianCharge c z).2 = collisionCartesianMomentum c z := by
    simp only [collisionCartesianCharge, collisionCartesianMomentum, collisionActiveMomentum,
      freeTotal_space, Fin.sum_univ_add, Fin.append_left, Fin.append_right, add_assoc]
  simp only [mem_preimage, he, A]

private theorem collisionCartesianInput_adjoint_momentum {S : Set Space3} (hS : MeasurableSet S)
    (p b d : ℕ) (u : CollisionCartesianL2 V h r p b d) :
    (movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d).adjoint
        (collisionCartesianMomentumCut c hS u) =
      x.F.charge.P (Prod.snd ⁻¹' S)
        ((movingOrderedWait_collisionCartesianInput x.F hV h r hSoft p b d).adjoint u) := by
  apply collisionAdjoint_intertwines
  · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (x.F.charge.symm _ (measurable_snd hS))
  · exact collisionIndicator_symmetric (hS.preimage (collisionCartesianMomentum_measurable c p b d))
  · exact collisionCartesianInput_momentum x hV hSoft hS p b d

set_option maxHeartbeats 1100000 in
private theorem collisionCartesianSum_momentum {C : ℝ} (hC : 0 ≤ C) (o i b a l : ℕ)
    (T : CollisionCartesianRows V h r o i b a l) (hT : ∀ s d, ‖T s d‖ ≤ C)
    {S : Set Space3} (hS : MeasurableSet S)
    (hComm : ∀ s d u, T s d (collisionCartesianMomentumCut c hS u) =
      collisionCartesianMomentumCut c hS (T s d u)) :
    Commute (movingOrderedWait_collisionCartesianSum x.F hV hSoft o i b a l hr hB hC T hT)
      (x.F.charge.P (Prod.snd ⁻¹' S)) := by
  let Q := x.F.charge.P (Prod.snd ⁻¹' S)
  ext v : 1
  let Hsum (u : x.H.E) := movingOrderedWait_collisionCartesianSum_hasSum x.F hV hSoft o i b a l hr hB hC T hT u
  refine HasSum.unique (Hsum (Q v)) (((Hsum v).mapL Q).congr_fun fun z => ?_)
  by_cases hz : (z.1 : ℝ) ≤ B*r^2
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_left hz, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul]
    rw [collisionCartesianInput_momentum x hV hSoft hS (z.1+i) (l+a) z.2 v, hComm,
      collisionCartesianInput_adjoint_momentum x hV hSoft hS (z.1+o) (l+b) z.2]
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_right hz, zero_apply, map_zero]

/-- Every spatial cut commutes with the all-occupation physical row
whenever the measured active row intertwines the original cuts. -/
theorem movingOrderedWait_collisionOfMeasuredRow_momentum (o i b a l : ℕ)
    (T : Lp ℂ 2 (dm (i+(l+a))) →L[ℂ] Lp ℂ 2 (dm (o+(l+b))))
    (hT : ∀ {S : Set Space3} (hS : MeasurableSet S) u,
      T (hardMomentumCut hS c.hbar (i+(l+a)) u) = hardMomentumCut hS c.hbar (o+(l+b)) (T u))
    {S : Set Space3} (hS : MeasurableSet S) :
    Commute (movingOrderedWait_collisionOfMeasuredRow x.F hV hSoft o i b a l T hr hB)
      (x.F.charge.P (Prod.snd ⁻¹' S)) := by
  unfold movingOrderedWait_collisionOfMeasuredRow movingOrderedWait_collisionOfActiveRow
  apply collisionCartesianSum_momentum x hV hSoft hr hB _ _ _ _ _ _ _ _ hS
  intro s d
  exact collisionInactiveLift_momentum _
    (collisionAnnularLift_momentum hV _ (collisionActiveCompress_momentum hV T hT) s) d hS

theorem MixedCollisionRow.separatedCountRow_momentum {j : ℕ} (A : MixedCollisionRow j)
    {S : Set Space3} (hS : MeasurableSet S) :
    Commute (A.separatedCountRow x.F hV hSoft hr hB) (x.F.charge.P (Prod.snd ⁻¹' S)) :=
  movingOrderedWait_collisionOfMeasuredRow_momentum x hV hSoft hr hB _ _ _ _ _
    (A.separatedOrdered c r) (fun hS u => A.separatedOrdered_momentum hS c r u) hS

/-- The real taper and the full original hard-count restriction
preserve commutation with every Borel spatial-charge cut. -/
theorem movingOrderedWait_physicalPairedCollision_momentum {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a start : ℝ) (n : ℕ)
    (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale n))
    {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {ι : Type*} (s : Finset ι)
    (A : ι → MixedCollisionRow (d.windows.stage (scale n)))
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ} (hχC : ∀ e, |χ e| ≤ C)
    {S : Set Space3} (hS : MeasurableSet S) :
    Commute (movingOrderedWait_physicalPairedCollision x d F a start n hV hSoft hL ha s A χ)
      (x.F.charge.P (Prod.snd ⁻¹' S)) := by
  unfold movingOrderedWait_physicalPairedCollision
  apply movingOrderedWait_collisionSandwich_momentum x d F a start n hχ hχC hS
  apply Commute.add_left
  · apply Commute.sum_left
    intro i hi
    exact (A i).separatedCountRow_momentum x hV hSoft (collisionScale_ge_one n)
      (collisionSoftCap_nonneg a hL ha) hS
  · apply Commute.sum_left
    intro i hi
    exact (A i).reverse.separatedCountRow_momentum x hV hSoft (collisionScale_ge_one n)
      (collisionSoftCap_nonneg a hL ha) hS

end QG.Scalar.Fields
