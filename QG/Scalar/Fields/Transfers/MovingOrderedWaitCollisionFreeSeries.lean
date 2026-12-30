import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianFree
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianSum

/-! Free limits of individual physical slices pass to the all-count
collision on the original Fock space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Recognition
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
open private collisionCartesianSlice_out collisionCartesianSlice_bound
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionCartesianSum

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

private theorem collisionAnnularProjection_free (p q : ℕ) (t : ℝ) (v : x.H.E) :
    trialAnnularProjection x.F hV p q (x.F.free t v) = x.F.free t (trialAnnularProjection x.F hV p q v) := by
  apply wave_extensionality x.F
  intro m
  filter_upwards [trialAnnularProjection_wave x.F hV p q m (x.F.free t v),
    trialAnnularProjection_wave x.F hV p q m v, fock_energy_bounded_wave x.F (forwardBB c.hbar t) m v,
    fock_energy_bounded_wave x.F (forwardBB c.hbar t) m (trialAnnularProjection x.F hV p q v)]
    with k hp hq hf hg
  change x.F.wave m (x.F.free t v) k = _ at hf
  change x.F.wave m (x.F.free t (trialAnnularProjection x.F hV p q v)) k = _ at hg
  by_cases hk : k ∈ trialAnnularSectorEvent V p q m
  · rw [hp, indicator_of_mem hk, hf, hg, hq, indicator_of_mem hk]
  · rw [hp, indicator_of_notMem hk, hg, hq, indicator_of_notMem hk, smul_zero]

private theorem collisionFree_norm_le (t : ℝ) (v : x.H.E) : ‖x.F.free t v‖ ≤ ‖v‖ := by
  have hf : ‖x.F.free t‖ ≤ 1 := boundedNorm _ (forwardBB c.hbar t) zero_le_one
    (fun e => (forwardNorm c.hbar t e).le)
  exact ((x.F.free t).le_of_opNorm_le hf v).trans_eq (one_mul _)

variable {h r B C : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand h r)

/-- The squared annular projection norms of the original incident
vector dominate all signed free dates in the two-count series. -/
theorem movingOrderedWait_collisionCartesianSeries_freeDecay (o i b a l : ℕ)
    (T : CollisionCartesianRows V h r o i b a l) (hT : ∀ s d, ‖T s d‖ ≤ C)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hC : 0 ≤ C) (v : x.H.E)
    (hLim : ∀ z, Tendsto (fun t => movingOrderedWait_collisionCartesianSlice x.F hV hSoft
      o i b a l (B := B) T z (x.F.free t v)) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => movingOrderedWait_collisionCartesianSum x.F hV hSoft o i b a l
      hr hB hC T hT (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  let S := movingOrderedWait_collisionCartesianSlice x.F hV hSoft o i b a l (B := B) T
  let A (t : ℝ) (z : ℕ × ℕ) := (S z).comp (x.F.free t)
  let D := trialAnnularRowPrice B o i C
  have hD : 0 ≤ D := by unfold D trialAnnularRowPrice; positivity
  have hOut (t z u) : trialAnnularProjection x.F hV (z.1+o) (z.2+(l+b)) (A t z u) = A t z u :=
    collisionCartesianSlice_out x.F hV hSoft o i b a l T z (x.F.free t u)
  have hPrice (t z u) : ‖A t z u‖^2 ≤ D^2 * ‖trialAnnularProjection x.F hV (z.1+i) (z.2+(l+a)) u‖^2 := by
    have hb := collisionCartesianSlice_bound x.F hV hSoft o i b a l hr hB hC T hT z (x.F.free t u)
    rw [collisionAnnularProjection_free x hV] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (collisionFree_norm_le x _ _) _) (sq_nonneg D))
  have ht := movingOrderedWait_collisionCountSum_tendsto x.F hV o i (l+b) (l+a)
    hD A hOut hPrice v hLim
  refine ht.congr fun t => ?_
  exact (movingOrderedWait_collisionCountSum_hasSum x.F hV o i (l+b) (l+a)
    (A t) (hOut t) (hPrice t) hD v).unique
      (movingOrderedWait_collisionCartesianSum_hasSum x.F hV hSoft o i b a l hr hB hC T hT (x.F.free t v))

end QG.Scalar.Fields
