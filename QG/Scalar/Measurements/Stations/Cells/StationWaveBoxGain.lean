import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxSeries
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageGain

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open ScalarModel.Null

/-- Finite sharp Fourier estimates give the joint time and angular rate on the smaller radius. -/
theorem stationWaveBoxGain {l A B b d δ : ℝ}
    (hl : 0 < l) (hA : 1 ≤ A) (hB : 1 ≤ B) (hb : 0 < b) (hd : b < d)
    (hδ : 0 < δ) {ψ ρ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hK : tsupport ψ ⊆ Ioo 0 l) (hρ : StationTimeCutoff (tsupport ψ) l ρ) :
    ∃ σ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {S : ℝ}, 1 ≤ S →
    ∀ {k : ℤ}, (0 ≤ k ∨ |Records.dialCenteredFreq l k| < σ*S) →
    ∃ T : Finset ℤ, ∀ {m : ModeIndex}, 0 < angular m →
    ∀ {Y : ℝ × ℝ → ℂ} {u v : ℝ × ℝ → ℝ},
      StationWaveAverageSystem l d A B (tsupport ψ) 37 m Y u v →
    ∀ {M : ℝ}, 0 ≤ M →
    (∀ r ∈ Ioo (0:ℝ) d,
      (∀ i : ℤ, ‖stationWaveAverage l i Y ρ r‖ ≤ M*(S+|(i:ℝ)|)^4) ∧
      ∀ i ∈ T, (0 ≤ i ∨ |Records.dialCenteredFreq l i| < δ*S) →
        ‖stationWaveAverage l i Y ρ r‖ ≤ M/(S+|(i:ℝ)|)^15) →
    ∀ r ∈ Ioo (0:ℝ) b,
      ‖stationWaveAverage l k Y ψ r‖ ≤ C*M / (S+|(k:ℝ)|+(m.degree:ℝ))^15 := by
  obtain ⟨σ, hσ, C, hC, series⟩ := stationWaveBoxSeries hl hδ hK hρ
  obtain ⟨D, hD, gain⟩ := stationWaveAverageGain hl hA hB hb hd hψ hK 21
  refine ⟨σ, hσ, D*C, mul_nonneg hD hC, ?_⟩
  intro S hS k hk
  obtain ⟨T, transfer⟩ := series hS hk
  refine ⟨T, ?_⟩
  intro m hm Y u v wave M hM bound
  let R := S+|(k:ℝ)|
  have hR : 1 ≤ R := hS.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hkR : |(k:ℝ)| ≤ R := le_add_of_nonneg_left (zero_le_one.trans hS)
  have hLow (φ : ℝ → ℝ) (hφ : StationWaveTimeTest l (tsupport ψ) 1 1 21 φ)
      (x : ℝ) (hx : x ∈ Ioo (0:ℝ) d) : ‖stationWaveAverage l k Y φ x‖ ≤ C*M/R^15 := by
    have hSlice : ContinuousOn (fun t => Y (t,x)) (Icc (0:ℝ) l) :=
      wave.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht, Ioo_subset_Icc_self hx⟩)
    exact transfer hM hSlice (bound x hx).1 (bound x hx).2 hφ
  intro r hr
  simpa only [mul_assoc, R] using gain hm wave hR hkR (mul_nonneg hC hM) hLow r hr

end QG.Scalar.Measurements.Stations
