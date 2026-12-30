import QG.Scalar.Measurements.Stations.Waves.StationWaveTestSeries
import QG.Scalar.Measurements.Stations.Waves.StationWaveTestSum
import QG.Scalar.Measurements.Stations.Waves.StationWaveTestFinite
import QG.Scalar.Measurements.Stations.Waves.StationWaveCover
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverage

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Transfer a finite set of sharp Fourier bounds to time tests on the plateau. -/
theorem stationWaveBoxSeries {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ)
    {J : Set ℝ} (hJ : J ⊆ Ioo 0 l) {ρ : ℝ → ℝ} (hρ : StationTimeCutoff J l ρ) :
    ∃ σ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {S : ℝ}, 1 ≤ S →
    ∀ {k : ℤ}, (0 ≤ k ∨ |Records.dialCenteredFreq l k| < σ*S) →
    ∃ T : Finset ℤ, ∀ {M : ℝ}, 0 ≤ M →
    ∀ {Y : ℝ × ℝ → ℂ} {r : ℝ}, ContinuousOn (fun t => Y (t,r)) (Icc (0:ℝ) l) →
    (∀ i : ℤ, ‖stationWaveAverage l i Y ρ r‖ ≤ M*(S+|(i:ℝ)|)^4) →
    (∀ i ∈ T, (0 ≤ i ∨ |Records.dialCenteredFreq l i| < δ*S) →
      ‖stationWaveAverage l i Y ρ r‖ ≤ M/(S+|(i:ℝ)|)^15) →
    ∀ {φ : ℝ → ℝ}, StationWaveTimeTest l J 1 1 21 φ →
      ‖stationWaveAverage l k Y φ r‖ ≤ C*M/(S+|(k:ℝ)|)^15 := by
  obtain ⟨P, hP, price⟩ := stationWaveTestSum hl 19
  obtain ⟨σ, hσ, H, hH, finite⟩ := stationWaveTestFinite hl hδ 4
  refine ⟨σ, hσ, H*P, mul_nonneg hH hP, ?_⟩
  intro S hS k hk
  obtain ⟨T, budget⟩ := finite hS hk
  refine ⟨T, ?_⟩
  intro M hM Y r hY hrough hsharp φ hφ
  obtain ⟨hSum, hWeighted, hTotal⟩ := price hJ hφ
  have hZero (t : ℝ) (ht : t ∉ J) : φ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => ht (hφ.support hs))
  have hEnd : φ 0 = φ l := by
    rw [hZero 0 (fun ht => (lt_irrefl (0:ℝ)) (hJ ht).1),
      hZero l (fun ht => (lt_irrefl l) (hJ ht).2)]
  let F (t : ℝ) := Y (t,r) * (ρ t : ℂ)
  have hF : ContinuousOn F (Icc (0:ℝ) l) :=
    hY.mul (Complex.continuous_ofReal.comp hρ.1.continuous).continuousOn
  have hSeries := stationWaveTestSeries hl hF hφ.smooth.continuous hEnd hSum k
  have hRead : (∫ t in (0:ℝ)..l, F t * (φ t : ℂ) * (fourier k (t : AddCircle l) : ℂ)) =
      stationWaveAverage l k Y φ r := by
    unfold stationWaveAverage
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ J
    · have hOne : ρ t = 1 := (hρ.2.2.2.2 t ht).eq_of_nhds
      simp only [F, hOne, Complex.ofReal_one, mul_one]
    · simp only [hZero t ht, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [hRead] at hSeries
  let U (i : ℤ) := stationWaveAverage l i Y ρ r
  change HasSum (fun j : ℤ => fourierCoeffOn hl (fun t => (φ t : ℂ)) j * U (k+j))
    (stationWaveAverage l k Y φ r) at hSeries
  have hbound := budget hM (u := fun i => ‖U i‖) hrough hsharp
  have hDen : 0 ≤ (S+|(k:ℝ)|)^15 :=
    pow_nonneg (add_nonneg (zero_le_one.trans hS) (abs_nonneg _)) _
  have hScale : 0 ≤ H*M/(S+|(k:ℝ)|)^15 := div_nonneg (mul_nonneg hH hM) hDen
  exact (stationWaveFixedSum hScale hSeries hWeighted hTotal hbound).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
