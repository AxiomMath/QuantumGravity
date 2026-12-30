import QG.Scalar.Scattering.LateTime.Angles.LatePairLogRow
import QG.Scalar.Scattering.LateTime.Angles.LateRestRow
import QG.Scalar.Scattering.PairComparison.PairBandSupport

/-! Read the physical adjusted pair kernel in log mass. The change
from log collision parameter to log mass multiplies the derivative
by two for every choice of positive G and ℏ. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands
open private ae_pairFraction_pos from QG.Scalar.Scattering.PairComparison.PairBandSupport

set_option maxHeartbeats 600000 in
theorem late_pair_poles {q : Shell 2} (hq : total q = (1,0)) :
    ∀ᵐ p ∂occupationRestMeasure 0, OffPairPoles 2 2 p q := by
  have hm : MeasurableSet {p : Shell 2 | OffPairPoles 2 2 p q} := by
    change MeasurableSet {p : Shell 2 | ∀ i j, 0 < pairDistance p q i j}
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    have hc := Measurable.of_uncurry_right (f := fun p q : Shell 2 => pairCos p q i j)
      (y := q) (measurable_pairCos i j)
    have hd : Measurable (fun p : Shell 2 => pairDistance p q i j) :=
      measurable_const.sub (hc.pow_const 2)
    exact measurableSet_lt measurable_const hd
  obtain ⟨b,rfl⟩ := late_unit_pair hq
  let Q := ((1,0) : Four)
  have hb : Measurable (boostedRestPair Q) := measurable_boostedRestPair.of_uncurry_left
  rw [occupationRestMeasure,occupationFibreMeasure,ite_eq_left unitOccupationTotal_future]
  apply (ae_map_iff hb.aemeasurable hm).mpr
  filter_upwards [ae_pairFraction_pos b] with a ha
  intro i j
  change 0 < pairDistance (boostedRestPair Q a) (boostedRestPair Q b) i j
  rw [pairDistance_boostedRestPair Q unitOccupationTotal_future,pairFraction_comm a b]
  positivity

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

private theorem late_pair_smooth {p q : Shell 2} (hp : total p = (1,0))
    (hq : total q = (1,0)) (i j : Spins 2) {x : ℝ}
    (hx : Real.exp x < min 1 (A.edge/2)) :
    ContDiffAt ℝ 1 (fun y => D.latePairJet 0 i j q y p) x := by
  let S := {y | Real.exp y < min 1 (A.edge/2)}
  let f (k : ℕ) (y : ℝ) := D.latePairJet k i j q y p
  have hs : IsOpen S := isOpen_lt Real.continuous_exp continuous_const
  have hj (k : ℕ) (y : ℝ) (hy : y ∈ S) : HasDerivAt (f k) (f (k+1) y) y :=
    D.late_pair_derivative k hp hq i j hy
  refine ContDiffOn.contDiffAt (s:=S) ?_ (hs.mem_nhds hx)
  apply (contDiffOn_one_iff_derivWithin hs.uniqueDiffOn).mpr
  refine ⟨fun y hy => (hj 0 y hy).differentiableAt.differentiableWithinAt,?_⟩
  have hc : ContinuousOn (f 1) S := fun y hy => (hj 1 y hy).continuousAt.continuousWithinAt
  exact hc.congr (fun y hy => (derivWithin_of_isOpen hs hy).trans (hj 0 y hy).deriv)

private theorem late_pair_value {p q : Shell 2} (hp : total p = (1,0))
    (hq : total q = (1,0)) (i j : Spins 2) {y : ℝ}
    (hy : Real.exp (2*y + Real.log (c.G/c.hbar)) < min 1 (A.edge/2)) :
    lateRestCurve (m:=0) (l:=0) (pairKernel (adjusted A D.adjustment) c true) p q i j y =
      D.latePairJet 0 i j q (2*y + Real.log (c.G/c.hbar)) p := by
  obtain ⟨a,rfl⟩ := late_unit_pair hp
  obtain ⟨b,rfl⟩ := late_unit_pair hq
  have hβ : ContDiffOn ℝ (0 : ℕ) (fun z => D.adjustment.β (Real.exp z)) (Iio 0) :=
    ((D.adjustment.smooth 0).comp_contDiff Real.contDiff_exp (fun z => Real.exp_pos z)).contDiffOn
  have hx := Real.exp_lt_one_iff.mp (hy.trans_le (min_le_left _ _))
  have hlog : logMassOfLogCollision c (2*y+Real.log (c.G/c.hbar)) = y := by
    unfold logMassOfLogCollision
    ring
  have h := measuredAdjustedQuarticLogJet_eq A c D.late_base_charge _ 0 hβ hx hy i j _
    unitOccupationTotal_future le_rfl a b
  simp only [iteratedDeriv_zero, hlog,trialPrescribedBlock_adjusted] at h
  simp only [lateRestCurve, Nat.zero_add,pow_zero,Complex.ofReal_one,one_mul]
  exact h.symm

set_option maxHeartbeats 650000 in
theorem late_pair_rest_jet {p q : Shell 2} (hp : total p = (1,0)) (hq : total q = (1,0))
    (i j : Spins 2) {C : ℝ}
    (h : ∀ x ≤ Real.log (fixedTotalTimedQuarticCap A), ‖D.latePairJet 0 i j q x p‖ ≤ C ∧
      2 * ‖D.latePairJet 1 i j q x p‖ ≤ C) :
    LateRestJet 0 (Real.exp (logMassOfLogCollision c (Real.log (fixedTotalTimedQuarticCap A)))) C
      (lateRestCurve (m:=0) (l:=0) (pairKernel (adjusted A D.adjustment) c true) p q i j) := by
  intro y hy
  let t (z : ℝ) := 2*z+Real.log (c.G/c.hbar)
  let f (x : ℝ) := D.latePairJet 0 i j q x p
  let g := lateRestCurve (m:=0) (l:=0) (pairKernel (adjusted A D.adjustment) c true) p q i j
  have hx : t y ≤ Real.log (fixedTotalTimedQuarticCap A) := by
    have hle := Real.exp_le_exp.mp hy.2
    unfold logMassOfLogCollision at hle
    unfold t
    linarith
  have he : Real.exp (t y) < min 1 (A.edge/2) :=
    ((Real.le_log_iff_exp_le (fixedTotalTimedQuarticCap_pos A)).mp hx).trans_lt
      (fixedTotalTimedQuarticCap_lt_edge A)
  have ht : ContDiff ℝ 1 t := by unfold t; fun_prop
  have hfg : g =ᶠ[𝓝 y] f ∘ t := by
    filter_upwards [(Real.continuous_exp.comp ht.continuous).continuousAt.eventually
      (Iio_mem_nhds he)] with z hz
    exact D.late_pair_value hp hq i j hz
  have hd : HasDerivAt t 2 y := by
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul 2).add_const (Real.log (c.G/c.hbar)))
  have hd' : HasDerivAt (f ∘ t) ((2:ℝ) • D.latePairJet 1 i j q (t y) p) y :=
    (D.late_pair_derivative 0 hp hq i j he).scomp y hd
  refine ⟨((D.late_pair_smooth hp hq i j he).comp y ht.contDiffAt).congr_of_eventuallyEq hfg,
    ?_,?_⟩
  · change ‖g y‖ ≤ C
    rw [hfg.eq_of_nhds]
    exact (h _ hx).1
  rw [hfg.deriv_eq,hd'.deriv,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (h _ hx).2

end SmoothMixedCollision
end QG.Scalar.Scattering
