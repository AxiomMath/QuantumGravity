import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionSpectatorFree
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionFreeSeries
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum

/-! Both free limits of the physical all-occupation mixed collision. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Recognition Canonical.LogMass Canonical.CellRegion Canonical.RadialDelay
open private collisionFibre_freeLimit from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionFibreFree
open private collisionScale_ge_one collisionSoftCap_nonneg
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
  {h r B : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r) (hr : 1 ≤ r) (hB : 0 ≤ B)

set_option maxHeartbeats 1100000 in
/-- The free limit of a fixed active row passes through both unchanged
soft occupations and their physical orthogonal sum. -/
theorem movingOrderedWait_collisionOfActiveRow_freeDecay (o i b a l : ℕ)
    (T : CollisionActiveL2 V h r i (l+a) →L[ℂ] CollisionActiveL2 V h r o (l+b))
    (hT : ∀ u, Tendsto (fun t => T (movingOrderedWait_collisionActiveFree (c := c) hV h r i (l+a) t u))
      (cocompact ℝ) (𝓝 0)) (v : x.H.E) :
    Tendsto (fun t => movingOrderedWait_collisionOfActiveRow x.F hV hSoft o i b a l T hr hB
      (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  unfold movingOrderedWait_collisionOfActiveRow
  apply movingOrderedWait_collisionCartesianSeries_freeDecay x hV hSoft
  intro z
  by_cases hz : (z.1 : ℝ) ≤ B*r^2
  · let S := movingOrderedWait_collisionAnnularLift hV T z.1
    let A := movingOrderedWait_collisionCartesianInput x.F hV h r hSoft (z.1+i) (l+a) z.2
    let J := movingOrderedWait_collisionSpectatorFubini V h r (z.1+i) (l+a) z.2
    let K := movingOrderedWait_collisionSpectatorFubini V h r (z.1+o) (l+b) z.2
    let R := (movingOrderedWait_collisionCartesianInput x.F hV h r hSoft (z.1+o) (l+b) z.2).adjoint
    have hS (u : CollisionActiveL2 V h r (z.1+i) (l+a)) :
        Tendsto (fun t => S (movingOrderedWait_collisionActiveFree (c := c) hV h r (z.1+i) (l+a) t u))
          (cocompact ℝ) (𝓝 0) :=
      movingOrderedWait_collisionAnnularLift_freeLimit hV T hT z.1 u _ fun t =>
        movingOrderedWait_collisionAnnularFubini_free hV z.1 i (l+a) t u
    have hA := collisionFibre_freeLimit S (movingOrderedWait_collisionActiveFree (c := c) hV h r (z.1+i) (l+a))
      (J (A v)) (fun t => J (A (x.F.free t v))) (fun t q => forward c.hbar t (freeTotal c.hbar q.1).1)
      (fun t q => forwardNorm c.hbar t (freeTotal c.hbar q.1).1)
      (fun t => movingOrderedWait_collisionSpectatorFubini_free hV x hSoft (z.1+i) (l+a) z.2 t v) hS
    have hK := (K.symm.continuous.tendsto 0).comp hA
    rw [map_zero] at hK
    have hR := (R.continuous.tendsto 0).comp hK
    rw [map_zero] at hR
    have ht := hR.const_smul (trialDividedLadderFactor r o i z.1 : ℂ)
    rw [smul_zero] at ht
    simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_left hz, smul_apply,
      ContinuousLinearMap.comp_apply]
    change Tendsto (fun t => (trialDividedLadderFactor r o i z.1 : ℂ) •
      R (K.symm (S.compLp (J (A (x.F.free t v)))))) (cocompact ℝ) (𝓝 0)
    exact ht
  · simp only [movingOrderedWait_collisionCartesianSlice, ite_eq_right hz, zero_apply]
    exact tendsto_const_nhds

theorem MixedCollisionRow.separatedCountRow_freeDecay {j : ℕ} (A : MixedCollisionRow j) (ϑ : Cutoff)
    (v : x.H.E) : Tendsto (fun t => A.separatedCountRow x.F hV hSoft hr hB (x.F.free t v))
      (cocompact ℝ) (𝓝 0) := by
  unfold MixedCollisionRow.separatedCountRow movingOrderedWait_collisionOfMeasuredRow
  apply movingOrderedWait_collisionOfActiveRow_freeDecay x hV hSoft hr hB
  exact movingOrderedWait_collisionActiveCompress_freeDecay hV h r (A.separatedOrdered c r)
    (A.separatedOrdered_freeDecay c r ϑ)

theorem movingOrderedWait_separatedCollisionSum_freeDecay {ι : Type*} {j : ℕ} (s : Finset ι)
    (rows : ι → MixedCollisionRow j) (ϑ : Cutoff) (v : x.H.E) :
    Tendsto (fun t => movingOrderedWait_separatedCollisionSum x.F hV hSoft hr hB s rows (x.F.free t v))
      (cocompact ℝ) (𝓝 0) := by
  simpa only [movingOrderedWait_separatedCollisionSum, sum_apply, Finset.sum_const_zero] using
    tendsto_finsetSum s (fun e _ => (rows e).separatedCountRow_freeDecay x hV hSoft hr hB ϑ v)

theorem movingOrderedWait_separatedCollisionPaired_freeDecay {ι : Type*} {j : ℕ} (s : Finset ι)
    (rows : ι → MixedCollisionRow j) (ϑ : Cutoff) (v : x.H.E) :
    Tendsto (fun t => movingOrderedWait_separatedCollisionPaired x.F hV hSoft hr hB s rows (x.F.free t v))
      (cocompact ℝ) (𝓝 0) := by
  simpa only [movingOrderedWait_separatedCollisionPaired, add_apply, Pi.add_apply, add_zero] using
    (movingOrderedWait_separatedCollisionSum_freeDecay x hV hSoft hr hB s rows ϑ v).add
      (movingOrderedWait_separatedCollisionSum_freeDecay x hV hSoft hr hB s (fun e => (rows e).reverse) ϑ v)

/-- The tapered physical collision has both strong limits along the
original Fock free flight at each dyadic stage. -/
theorem movingOrderedWait_physicalPairedCollision_freeDecay {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a start : ℝ) (n : ℕ)
    (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale n))
    {L : ℝ} (hL : 0 < L) (ha : 0 ≤ a) {ι : Type*} (s : Finset ι)
    (rows : ι → MixedCollisionRow (d.windows.stage (scale n))) (ϑ : Cutoff)
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ} (hχC : ∀ e, |χ e| ≤ C) (v : x.H.E) :
    Tendsto (fun t => movingOrderedWait_physicalPairedCollision x d F a start n hV hSoft hL ha s rows χ
      (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  unfold movingOrderedWait_physicalPairedCollision
  exact movingOrderedWait_collisionSandwich_decay x d F a start n hχ hχC _
    (movingOrderedWait_separatedCollisionPaired_freeDecay x hV hSoft
      (collisionScale_ge_one n) (collisionSoftCap_nonneg a hL ha) s rows ϑ) v

end QG.Scalar.Fields
