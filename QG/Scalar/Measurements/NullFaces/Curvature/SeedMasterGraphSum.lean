import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Sum the paired mode comparisons and identify the finite-family graph integrals. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped BigOperators ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def seedMasterMateIndex (j : ModeIndex) : ModeIndex :=
  match j.type with
  | .odd => j
  | .polar => ⟨.scalar,j.degree,j.component,fun h => (h rfl).elim⟩
  | .scalar => if h : 2 ≤ j.degree then ⟨.polar,j.degree,j.component,fun _ => h⟩ else j

private theorem seedMasterMateIndex_involutive : Function.Involutive seedMasterMateIndex := by
  rintro ⟨species,d,i,h⟩
  cases species with
  | odd => rfl
  | polar =>
    have hd : 2 ≤ d := h (by decide)
    simp [seedMasterMateIndex,hd]
  | scalar =>
    by_cases hd : 2 ≤ d
    · have hFirst : seedMasterMateIndex ⟨.scalar,d,i,h⟩ =
          ⟨.polar,d,i,fun _ => hd⟩ := by simp [seedMasterMateIndex,hd]
      rw [hFirst]
      rfl
    · simp [seedMasterMateIndex,hd]

/-- Swap the scalar and polar copies of a high even harmonic. -/
def seedMasterMate : Equiv.Perm ModeIndex :=
  ⟨seedMasterMateIndex,seedMasterMateIndex,seedMasterMateIndex_involutive,seedMasterMateIndex_involutive⟩

@[simp]
theorem seedMasterMate_odd {j : ModeIndex} (h : j.type = .odd) : seedMasterMate j = j := by
  change seedMasterMateIndex j = _
  simp [seedMasterMateIndex,h]

@[simp]
theorem seedMasterMate_scalar_low {j : ModeIndex} (h : j.type = .scalar) (hd : j.degree < 2) :
    seedMasterMate j = j := by
  change seedMasterMateIndex j = _
  simp [seedMasterMateIndex,h,not_le.mpr hd]

@[simp]
theorem seedMasterMate_scalar_high {j : ModeIndex} (h : j.type = .scalar) (hd : 2 ≤ j.degree) :
    seedMasterMate j = ⟨.polar,j.degree,j.component,fun _ => hd⟩ := by
  change seedMasterMateIndex j = _
  simp [seedMasterMateIndex,h,hd]

@[simp]
theorem seedMasterMate_polar {j : ModeIndex} (h : j.type = .polar) :
    seedMasterMate j = ⟨.scalar,j.degree,j.component,fun hn => (hn rfl).elim⟩ := by
  change seedMasterMateIndex j = _
  simp [seedMasterMateIndex,h]

@[simp]
theorem seedMasterMate_apply_apply (j : ModeIndex) : seedMasterMate (seedMasterMate j) = j :=
  seedMasterMateIndex_involutive j

@[simp]
theorem seedMasterMate_degree (j : ModeIndex) : (seedMasterMate j).degree = j.degree := by
  cases h : j.type with
  | odd => rw [seedMasterMate_odd h]
  | polar => rw [seedMasterMate_polar h]
  | scalar =>
    by_cases hd : 2 ≤ j.degree
    · rw [seedMasterMate_scalar_high h hd]
    · rw [seedMasterMate_scalar_low h (Nat.lt_of_not_ge hd)]

@[simp]
theorem seedMasterMate_component (j : ModeIndex) : (seedMasterMate j).component.val = j.component.val := by
  cases h : j.type with
  | odd => rw [seedMasterMate_odd h]
  | polar => rw [seedMasterMate_polar h]
  | scalar =>
    by_cases hd : 2 ≤ j.degree
    · rw [seedMasterMate_scalar_high h hd]
    · rw [seedMasterMate_scalar_low h (Nat.lt_of_not_ge hd)]

/-- Pairwise comparison implies summability and both bounds for the full
mode sum. Each paired series sums to twice its original series. -/
theorem seedMaster_graphSum (X Y : ModeIndex → ℝ) {x L U : ℝ}
    (hx : HasSum X x) (_hX : ∀ j, 0 ≤ X j) (hY : ∀ j, 0 ≤ Y j)
    (_hl : 0 < L) (_hu : 0 < U)
    (h : ∀ j, L * (X j + X (seedMasterMate j)) ≤ Y j + Y (seedMasterMate j) ∧
      Y j + Y (seedMasterMate j) ≤ U * (X j + X (seedMasterMate j))) :
    Summable Y ∧ L * x ≤ (∑' j, Y j) ∧ (∑' j, Y j) ≤ U * x := by
  have hxMate : HasSum (fun j => X (seedMasterMate j)) x := seedMasterMate.hasSum_iff.mpr hx
  have hxPair := hx.add hxMate
  have hxLow := hxPair.mul_left L
  have hxHigh := hxPair.mul_left U
  have hy : Summable Y := Summable.of_nonneg_of_le hY
    (fun j => (le_add_of_nonneg_right (hY (seedMasterMate j))).trans (h j).2) hxHigh.summable
  have hyMate : HasSum (fun j => Y (seedMasterMate j)) (∑' j, Y j) :=
    seedMasterMate.hasSum_iff.mpr hy.hasSum
  have hyPair := hy.hasSum.add hyMate
  have hLow := hxLow.summable.tsum_le_tsum (fun j => (h j).1) hyPair.summable
  have hHigh := hyPair.summable.tsum_le_tsum (fun j => (h j).2) hxHigh.summable
  rw [hxLow.tsum_eq,hyPair.tsum_eq] at hLow
  rw [hyPair.tsum_eq,hxHigh.tsum_eq] at hHigh
  exact ⟨hy,by linarith only [hLow],by linarith only [hHigh]⟩

/-- Scalar mode energy density on the tilted areal graph. -/
def seedMasterGraphDensity (s R a : ℝ) (Y : QuotientPoint → ℝ) (r : ℝ) : ℝ :=
  let p : QuotientPoint := (s * (R - r),r)
  (radialSliceDeriv Y p)^2 + (angularSliceDeriv Y p)^2 + (1 + a / p.2^2) * (Y p)^2

/-- Integrated graph energy of one mode in the areal radius. -/
def seedMasterGraphMode (s R a : ℝ) (Y : QuotientPoint → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, seedMasterGraphDensity s R a Y r

theorem seedMasterGraphDensity_nonneg {s R a : ℝ} (ha : 0 ≤ a) (Y : QuotientPoint → ℝ) (r : ℝ) :
    0 ≤ seedMasterGraphDensity s R a Y r := by
  unfold seedMasterGraphDensity
  positivity

/-- Each member of a finite nonnegative family is integrable if the graph
sum is integrable. Its mode energy is nonnegative and the integral of the
family is the sum of its mode energies. -/
theorem seedMaster_graphModes_integral {ι : Type*} [Fintype ι]
    (s R : ℝ) (a : ι → ℝ) (Y : ι → QuotientPoint → ℝ)
    (_hs : 0 < s) (hR : 0 < R) (ha : ∀ i, 0 ≤ a i)
    (hY : ∀ i r, r ∈ Ioc 0 R → ContDiffAt ℝ 2 (Y i) (s * (R - r),r))
    (hInt : IntervalIntegrable (fun r => ∑ i, seedMasterGraphDensity s R (a i) (Y i) r) volume 0 R) :
    (∀ i, IntervalIntegrable (seedMasterGraphDensity s R (a i) (Y i)) volume 0 R) ∧
      (∀ i, 0 ≤ seedMasterGraphMode s R (a i) (Y i)) ∧
      (∫ r in (0 : ℝ)..R, ∑ i, seedMasterGraphDensity s R (a i) (Y i) r) =
        ∑ i, seedMasterGraphMode s R (a i) (Y i) := by
  let p (r : ℝ) : QuotientPoint := (s * (R - r),r)
  have hp : Continuous p := (continuous_const.mul (continuous_const.sub continuous_id)).prodMk continuous_id
  have hCont (i : ι) : ContinuousOn (seedMasterGraphDensity s R (a i) (Y i)) (Ioc 0 R) := by
    intro r hr
    have hi : ContDiffAt ℝ 2 (Y i) (p r) := hY i r hr
    have hRadial := (radialSliceDeriv_contDiffAt (m := 1) hi).continuousAt.comp hp.continuousAt
    have hAngularAt : ContinuousAt (angularSliceDeriv (Y i)) (p r) := by
      have hf : ContDiffAt ℝ 0 (fderiv ℝ (Y i)) (p r) := hi.fderiv_right (by norm_num)
      refine ((hf.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).continuousAt).congr_of_eventuallyEq ?_
      exact (hi.eventually (by simp)).mono fun _ hq => angularSliceDeriv_eq (hq.differentiableAt two_ne_zero)
    have hAngular := hAngularAt.comp hp.continuousAt
    have hValue := hi.continuousAt.comp hp.continuousAt
    have hWeight : ContinuousAt (fun t : ℝ => 1 + a i / t^2) r :=
      continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr.1.ne'))
    exact (((hRadial.pow 2).add (hAngular.pow 2)).add (hWeight.mul (hValue.pow 2))).continuousWithinAt
  have hIndividual (i : ι) : IntervalIntegrable (seedMasterGraphDensity s R (a i) (Y i)) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hInt ⊢
    refine hInt.mono' ((hCont i).aestronglyMeasurable measurableSet_Ioc) ?_
    refine Eventually.of_forall fun r => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (seedMasterGraphDensity_nonneg (ha i) (Y i) r)]
    exact Finset.single_le_sum (fun j _ => seedMasterGraphDensity_nonneg (ha j) (Y j) r)
      (Finset.mem_univ i)
  refine ⟨hIndividual,fun i => intervalIntegral.integral_nonneg hR.le
    (fun r _ => seedMasterGraphDensity_nonneg (ha i) (Y i) r),?_⟩
  exact intervalIntegral.integral_finsetSum (fun i _ => hIndividual i)

end QG.Scalar.Measurements.Stations
