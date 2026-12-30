import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent
import QG.Scalar.Measurements.Stations.Waves.StationWaveWeighted

/-! The weighted current and its integral on the upper graph. -/

open MeasureTheory
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false

theorem stationWaveJoined {D B : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B) (j : ℕ)
    (E F : ℕ → ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hReg : ∀ i ≤ j, ContDiffAt ℝ 1 (E i) p ∧ ContDiffAt ℝ 1 (F i) p)
    (hE : ∀ i ≤ j, 0 ≤ E i p)
    (hDiv : ∀ i ≤ j, |angularSliceDeriv (E i) p + radialSliceDeriv (F i) p| ≤
      B * (E i p + D^2 * ∑ a ∈ Finset.range i, E a p)) :
    let A := fun z => stationWaveWeight D j (fun i => E i z)
    let G := fun z => stationWaveWeight D j (fun i => F i z)
    ContDiffAt ℝ 1 A p ∧ ContDiffAt ℝ 1 G p ∧
      |angularSliceDeriv A p + radialSliceDeriv G p| ≤ B*((j:ℝ)+1)*A p := by
  intro A G
  let w (i : ℕ) := D^(2*(j-i))
  have hIndex {i : ℕ} (hi : i ∈ Finset.range (j+1)) : i ≤ j :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hA : angularSliceDeriv A p = ∑ i ∈ Finset.range (j+1), w i * angularSliceDeriv (E i) p :=
    (HasDerivAt.fun_sum (u := Finset.range (j+1)) fun i hi =>
      (seedUpper_sliceU (hReg i (hIndex hi)).1.differentiableAt_one).const_mul (w i)).deriv
  have hG : radialSliceDeriv G p = ∑ i ∈ Finset.range (j+1), w i * radialSliceDeriv (F i) p :=
    (HasDerivAt.fun_sum (u := Finset.range (j+1)) fun i hi =>
      (seedUpper_sliceR (hReg i (hIndex hi)).2.differentiableAt_one).const_mul (w i)).deriv
  refine ⟨ContDiffAt.sum (fun i hi => contDiffAt_const.mul (hReg i (hIndex hi)).1),
    ContDiffAt.sum (fun i hi => contDiffAt_const.mul (hReg i (hIndex hi)).2), ?_⟩
  have hJoin : angularSliceDeriv A p + radialSliceDeriv G p =
      stationWaveWeight D j (fun i => angularSliceDeriv (E i) p + radialSliceDeriv (F i) p) := by
    rw [hA, hG]
    simp only [stationWaveWeight, w, mul_add, Finset.sum_add_distrib]
  rw [hJoin]
  exact stationWaveWeight_div hD hB j _ _ hE hDiv

theorem stationWaveWeight_integral {D R : ℝ} (j : ℕ) (E : ℕ → ℝ → ℝ)
    (hi : ∀ i ≤ j, IntervalIntegrable (E i) volume 0 R) :
    (∫ r in (0:ℝ)..R, stationWaveWeight D j (fun i => E i r)) =
      stationWaveWeight D j (fun i => ∫ r in (0:ℝ)..R, E i r) := by
  unfold stationWaveWeight
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i hMem
    exact (hi i (Nat.le_of_lt_succ (Finset.mem_range.mp hMem))).const_mul _


end QG.Scalar.Measurements.Stations
