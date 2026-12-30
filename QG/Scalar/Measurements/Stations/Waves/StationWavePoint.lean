import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
import QG.Scalar.Measurements.Stations.Waves.StationWaveForce

/-! Pointwise current bounds for every time jet through the prescribed order. -/

open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- One constant controls the current divergence at every order through `d`. -/
theorem stationWavePoint {B : ℝ} (hB : 1 ≤ B) (d : ℕ) :
    ∃ C > (0:ℝ), ∀ {D : ℝ}, 1 ≤ D → ∀ (W V Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      ContDiffAt ℝ 1 W p → ContDiffAt ℝ (↑d : WithTop ℕ∞) V p →
      ContDiffAt ℝ (↑(d+2) : WithTop ℕ∞) Y p →
      1 ≤ W p → D^2 ≤ B * W p → |angularSliceDeriv W p| ≤ B * W p →
      |W p - V p| ≤ B → (∀ i, 0 < i → i ≤ d → |stationWaveTime V i p| ≤ B * D^2) →
      ∀ j ≤ d, stationWaveTime (stationWaveResidual V Y) j p = 0 →
        let E := fun i => stationWaveDensity W (stationWaveTime Y i)
        let F := fun i => stationWaveFlux (stationWaveTime Y i)
        ContDiffAt ℝ 1 (E j) p ∧ ContDiffAt ℝ 1 (F j) p ∧
        |angularSliceDeriv (E j) p + radialSliceDeriv (F j) p| ≤
          C * (E j p + D^2 * ∑ i ∈ Finset.range j, E i p) := by
  obtain ⟨C, hC, hForce⟩ := stationWaveForce hB d
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B+1+C, by positivity, ?_⟩
  intro D hD W V Y p hW hV hY hWpos hScale hWeight hMain hPotential j hj hEq E F
  have hW₀ : 0 ≤ W p := zero_le_one.trans hWpos
  have hYj : ContDiffAt ℝ (↑(j+2) : WithTop ℕ∞) Y p :=
    hY.of_le (by exact_mod_cast Nat.add_le_add_right hj 2)
  have hJet : ContDiffAt ℝ 2 (stationWaveTime Y j) p :=
    stationWaveTime_regular j 2 (by simpa only [Nat.add_comm 2 j] using hYj)
  have hResidual := stationWaveDerivative W j (hV.of_le (by exact_mod_cast hj)) hYj hEq
  have hMainTime : |W p - stationWaveTime V 0 p| ≤ B := by
    simpa only [stationWaveTime, iteratedDeriv_zero, Prod.eta] using hMain
  have hForcej :=
    hForce hD W (fun i => stationWaveTime V i p) (stationWaveTime Y) p
      hWpos hScale hMainTime hPotential j hj hResidual
  obtain ⟨hE, hF, _⟩ := stationWaveCurrent hW hJet
  refine ⟨hE, hF, ?_⟩
  have hLower : 0 ≤ D^2 * ∑ i ∈ Finset.range j, E i p := by
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
    dsimp only [E, stationWaveDensity]
    positivity
  calc
    _ ≤ (B+1) * E j p + (stationWaveResidual W (stationWaveTime Y j) p)^2 :=
      stationWaveCurrent_bound hW hJet hB₀ hW₀ hWeight
    _ ≤ (B+1) * (E j p + D^2 * ∑ i ∈ Finset.range j, E i p) +
        C * (E j p + D^2 * ∑ i ∈ Finset.range j, E i p) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hLower) (by positivity)) hForcej
    _ = _ := (add_mul _ _ _).symm

end QG.Scalar.Measurements.Stations
