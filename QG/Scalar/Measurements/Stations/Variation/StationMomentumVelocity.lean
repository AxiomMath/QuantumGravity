import QG.Scalar.Fields.Peierls.WaitBoundaryPairParameter
import QG.Scalar.Fields.Peierls.WaitRestoredVelocity
import QG.Scalar.Measurements.Stations.Variation.StationMomentumAdvection
import QG.Scalar.Measurements.Stations.Variation.StationMomentumSpeed

/-! The initial metric velocity variation on the actual affine metric path. -/

noncomputable section

open Filter QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Geometry (MatVariation)

open QG.Scalar.Fields QG.Scalar.Geometry.ADM in
theorem stationMomentum_velocity {x : Space3} {c : Constants}
    (g u : Metric4) (k : Function3) (W : Vector3) (K : ℝ) (T : Mat3)
    (hK : 0 < K) (hk : k x = K^2) (hT : T.trace = 0)
    (hg : ∀ i j, DifferentiableAt ℝ (fun p => g p i j) (0,x))
    (hu : ∀ i j, DifferentiableAt ℝ (fun p => u p i j) (0,x)) :
    let q : Four := (0,x)
    let G := affineMetric g u
    let H (s : ℝ) (p : Four) := spatialBlock (G s p)
    let V (s : ℝ) (i : Axis) (p : Four) := shiftOf (G s p) i
    let N (s : ℝ) (p : Four) := blockLapse (G s p)
    (∀ i j, ContDiffAt ℝ ∞ (fun z : ℝ × Four => H z.1 z.2 i j) (0,q)) →
    (∀ i, ContDiffAt ℝ ∞ (fun z : ℝ × Four => V z.1 i z.2) (0,q)) →
    DifferentiableAt ℝ (fun s => N s q) 0 →
    (∀ᶠ s in 𝓝 (0 : ℝ), (H s q).PosDef ∧ 0 < N s q) →
    (∀ y, H 0 (0,y) = k y • (1 : Mat3)) →
    (∀ i y, V 0 i (0,y) = 0) →
    (∀ i y, deriv (fun s => V s i (0,y)) 0 = W i y) →
    boundaryGeometricMomentum c g q = 0 →
    MatVariation (fun s => boundaryGeometricMomentum c (G s) q) T →
    ∀ i j : Axis, d4 (fun p => u p i.succ j.succ) 0 q =
      2 * N 0 q * c.gamma * K * T i j +
        ((∑ l : Axis, W l x * partialD k l x) * kr i j +
        k x * (partialD (W j) i x + partialD (W i) j x)) := by
  intro q G H V N hH hV hN hPos hH₀ hV₀ hW hP₀ hP i j
  let P (s : ℝ) := boundaryGeometricMomentum c (G s) q
  have hPzero : P 0 = 0 := by
    simpa only [P, G, affineMetric_zero] using hP₀
  have hMetricZero : H 0 q = K^2 • (1 : Mat3) := hk ▸ hH₀ x
  have hMetricVariation : MatVariation (fun s => H s q) (spatialBlock (u q)) := by
    intro a b
    exact hasDerivAt_affine_value (g q a.succ b.succ) (u q a.succ b.succ)
  have hTime (s : ℝ) : d4 (fun p => H s p i j) 0 q =
      d4 (fun p => g p i.succ j.succ) 0 q + s * d4 (fun p => u p i.succ j.succ) 0 q :=
    d4_affine (hg i.succ j.succ) (hu i.succ j.succ) s 0
  have hTimeVariation : HasDerivAt (fun s => d4 (fun p => H s p i j) 0 q)
      (d4 (fun p => u p i.succ j.succ) 0 q) 0 := by
    simp only [hTime]
    exact hasDerivAt_affine_value _ _
  have hNormal := stationMomentum_speed (P := P) hK hMetricVariation hP hN hMetricZero hPzero hT c.gamma i j
  have hAdvection := stationMomentum_advection H V hH hV k W hH₀ hV₀ hW i j
  apply hTimeVariation.unique
  apply (hNormal.fun_add hAdvection).congr_of_eventuallyEq
  filter_upwards [hPos] with s hs
  have hMomentum : tensorLegendreRate c (H s) (N s) (V s) q = P s := rfl
  simpa only [hMomentum, q, add_assoc] using
    (metricRate_eq_of_tensorLegendreRate c (V := V s) hs.1 hs.2.ne' i j)

end QG.Scalar.Measurements.Stations
