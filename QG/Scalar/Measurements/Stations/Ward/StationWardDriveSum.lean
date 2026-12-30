import QG.Scalar.Measurements.Stations.Ward.StationWardComponents
import QG.Scalar.Measurements.Stations.Ward.StationWardForceMass
import QG.Scalar.Measurements.Stations.Ward.StationWardForceModes

/-! A uniform forced estimate on every finite physical angular list. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

/-- A polar partner can lie outside the list. Its extra evolution costs
no further input because its source vanishes. -/
theorem stationWardDriveSum {b N M : ℝ} (hb : 0 < b) (hN : 1 ≤ N) (hM : N ≤ M) :
    ∃ K > (0:ℝ), ∀ {c : Constants} {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {τ a : ℝ} {p θ : Param}
      {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
      {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
      (C : StationRankCone D B θ u v H),
    C.Bounds M → StationWaveControl b 0 N 0 u v →
    ∀ {h : ℝ}, h < b → ∀ {f : ModeIndex → QuotientPoint → ℝ}
      (Y : StationWardAdvanced C h f) (J : Finset ModeIndex),
    (∀ j, Continuous (f j)) → (∀ j ∉ J, f j = 0) →
    (∑ j ∈ J, stationWardDriveCost b (Y.component j)) ≤
      K * ∑ j ∈ J, stationWardForceCost b (f j) := by
  obtain ⟨L,hL,point⟩ := stationWardForceModes hN hM
  obtain ⟨K,hK,price⟩ := stationWardForceMass hb hN hL
  refine ⟨K,hK,?_⟩
  intro c x e χ hχ τ a p θ D B H u v C bounds control h hh f Y J hf off
  have residual := point C bounds control Y
  obtain ⟨S,P,ho,_,_,split⟩ := stationModePairs J
  apply Y.drive_sum J S P ho split off
  · intro j hj
    have driven := Y.driven j
    rw [Y.component_scalar j (ho j hj)] at driven
    have hPoint (q : QuotientPoint) (ht : 0 ≤ q.1) (hb : q.1+q.2 ≤ b) (hr : 0 < q.2) :=
      (residual q ht hb hr).1 j (ho j hj)
    simpa only [Fintype.sum_unique] using
      price control hh (order true j) (fun _ : Unit => Y.scalar j) (fun _ => f j)
        (fun _ => driven) (fun _ => hf j)
        (fun q ht hb hr => by simpa only [Fintype.sum_unique] using hPoint q ht hb hr)
  · intro m _
    refine price control hh m.1.val (fun i q => Y.polar m q i)
      (fun i => f (seedMasterHighPair m.1.property m.2 i)) ?_ (fun _ => hf _)
      (fun q ht hb hr => (residual q ht hb hr).2 m)
    intro i
    rw [← Y.component_pair m i]
    exact Y.driven _

end QG.Scalar.Measurements.Stations
