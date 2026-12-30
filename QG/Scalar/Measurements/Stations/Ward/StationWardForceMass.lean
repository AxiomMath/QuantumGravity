import QG.Scalar.Measurements.Stations.Ward.StationWardForceEnergy
import QG.Scalar.Measurements.Stations.Rays.StationCapResidual

/-! Uniform cost for forced multiplets of arbitrary centrifugal order. -/

noncomputable section

open Filter Set MeasureTheory QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- One constant works for every angular order and every admissible coefficient pair.
The time-dependent mass has a continuous scaled representative even at the axis. -/
theorem stationWardForceMass {b N L : ℝ} (hb : 0 < b) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∃ K > (0:ℝ), ∀ {ι : Type} [Fintype ι] {u v : ℝ × ℝ → ℝ},
    StationWaveControl b 0 N 0 u v → ∀ {h : ℝ}, h < b →
    ∀ (n : ℕ) (Y f : ι → ℝ × ℝ → ℝ),
    (∀ i, StationWardDriven b h (Y i)) → (∀ i, Continuous (f i)) →
    (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1+p.2 ≤ b → 0 < p.2 →
      let W := stationCapMass u n
      (∑ i, (stationWaveResidual W (Y i) p)^2) ≤
        L * (∑ i, stationWaveDensity W (Y i) p) + 2 * ∑ i, (f i p)^2) →
    (∑ i, stationWardDriveCost b (Y i)) ≤ K * ∑ i, stationWardForceCost b (f i) := by
  obtain ⟨A,hA,price⟩ := stationCapResidual hN hL
  let C := max A L
  have hC : 1 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨2 * Real.exp ((2*C+1+1)*b),by positivity,?_⟩
  intro ι inst u v control h hh n Y f hY hf residual
  let W := stationCapMass u n
  let k := fun p : ℝ × ℝ => p.2^2 + (n:ℝ)*(n+1)*(1+p.2^2*u p)
  have hu : ContinuousOn u (seedMasterGraphTriangle 1 b) := by
    intro p hp
    obtain ⟨ht,hb'⟩ := stationWaveBall_mem hp
    exact (control.regular p ht hb' hp.1.1).1.continuousAt.continuousWithinAt
  have hk : ContinuousOn k (seedMasterGraphTriangle 1 b) :=
    (continuous_snd.continuousOn.pow 2).add (continuousOn_const.mul
      (continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hu)))
  have hw (p : ℝ × ℝ) (hp : p ∈ seedMasterGraphTriangle 1 b) (hx : 0 < p.2) :
      k p = p.2^2 * W p ∧ ContDiffAt ℝ 1 W p ∧ 1 ≤ W p ∧ |angularSliceDeriv W p| ≤ C*W p := by
    obtain ⟨ht,hb'⟩ := stationWaveBall_mem hp
    obtain ⟨reg,one,dt,_⟩ := price control n p ht hb' hx
    refine ⟨?_,reg,one,dt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_le_one.trans one))⟩
    unfold k W stationCapMass
    field_simp [hx.ne']
  apply stationWardForceEnergy hb hh hC hk hw hY hf
  intro p hp hx
  obtain ⟨ht,hb'⟩ := stationWaveBall_mem hp
  refine (residual p ht hb' hx).trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_right (le_max_right _ _)
  refine Finset.sum_nonneg fun i _ => ?_
  have hW : 0 ≤ W p := zero_le_one.trans (hw p hp hx).2.2.1
  change 0 ≤ stationWaveDensity W (Y i) p
  unfold stationWaveDensity
  positivity

end QG.Scalar.Measurements.Stations
