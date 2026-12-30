import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue
import QG.Scalar.Measurements.Stations.Cells.StationCellChange
import QG.Scalar.Measurements.Stations.Cells.StationCellJetSupport
import QG.Scalar.Measurements.Stations.Cells.StationCellTransverse

/-! Smoothness and support of evaluated transverse jets and the image of the scaled cell. -/

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Angular evaluation and division by the constant width preserve the smoothness and
interior support of the transverse jet. -/
theorem StationCellWave.transverse_smooth (W : StationCellWave) (f : ℝ → ℝ) (a : ℝ)
    (hf : tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3)) {j : ℕ}
    (hM : ∀ i, i < j → ∀ k, k < i + 2 → W.moment f i k = 0)
    (hD : ∀ k x, x ∈ Icc (-(1/2:ℝ)) (1/2) → ContDiffAt ℝ ∞ (W.jet f j k) x) :
    ContDiff ℝ ∞ (W.transverse f a j) ∧
      tsupport (W.transverse f a j) ⊆ Ioo (-(1/3:ℝ)) (1/3) := by
  have hSupport := W.jet_support f hf hM
  have hJet (k : ℕ) : ContDiff ℝ ∞ (W.jet f j k) :=
    stationCell_global (hSupport k) (hD k)
  have hEval : ContDiff ℝ ∞ (W.evalJet f a j) := by
    unfold evalJet
    exact ContDiff.sum fun k _ => contDiff_const.mul (hJet k)
  refine ⟨hEval.div_const _, ?_⟩
  intro x hx
  by_contra hx'
  have hZero : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range (j + 1), W.jet f j k y = 0 := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact notMem_tsupport_iff_eventuallyEq.mp (fun hk => hx' (hSupport k hk))
  have hEq : W.transverse f a j =ᶠ[𝓝 x] 0 := by
    filter_upwards [hZero] with y hy
    have hEvalZero : W.evalJet f a j y = 0 := by
      unfold evalJet
      exact Finset.sum_eq_zero fun k hk => by rw [hy k hk, mul_zero]
    simp [transverse, hEvalZero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hEq) hx

/-- The increasing smooth coordinate maps the closed cell onto the closed interval
between the images of its endpoints. -/
theorem stationCellImage {X : ℝ → ℝ}
    (hX : ∀ x ∈ Icc (-(1/2:ℝ)) (1/2), ContDiffAt ℝ ∞ X x ∧ 0 < deriv X x) :
    X '' Icc (-(1/2:ℝ)) (1/2) = Icc (X (-(1/2))) (X (1/2)) := by
  have hContinuous : ContinuousOn X (Icc (-(1/2:ℝ)) (1/2)) :=
    fun x hx => (hX x hx).1.continuousAt.continuousWithinAt
  exact hContinuous.image_Icc_of_monotoneOn (by norm_num) (stationCellChange hX).1.monotoneOn

end QG.Scalar.Measurements.Stations
