import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Geometry.Flow.TangentRestart
import QG.Scalar.Measurements.Stations.Variation.StationVaryStrong

/-! Reversible tangent intervals on the signed singleton strip. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Restrict the seed size for a fixed interval. The two already matched
singleton histories determine both maps throughout the interval. -/
theorem stationVary_matched {c : Constants} {F : Geometry.EinsteinFlow c}
    {C : Chart c} {e : Canonical.Evolution C} {S : History → Tangent}
    (hF : QG.Scalar.Integration.PilotBounds F e S) {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, d ≤ e.small ∧ ∃ K ≥ 1, ∃ B ≥ 1,
      ∀ {z : Label}, xNorm 6 (energyData c z) ≤ d →
        Canonical.Regular e [(z, -r)] → Canonical.Regular e [(z,r)] →
        ∀ t ∈ Ioo (-r) r, let y := energyData c z
          ∃ T U, |t| < T ∧ 2*|t| ≤ U ∧
            F.TangentInterval K y T ∧ F.TangentInterval K (F.flow y t) U ∧
            F.flow (F.flow y t) (-t) =ᵐ[volume] y ∧
            (∀ᶠ s in 𝓝 t, Geometry.TangentBound B (S [(z,s)])) ∧
            (∀ a, Amplitude a → ContinuousAt (fun s => ampLp ((S [(z,s)]).inverse a)) t) ∧
            ∀ᶠ s in 𝓝 t, ∀ v, Geometry.AmpCore c v →
              (S [(z,s)]).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent y v s) := by
  obtain ⟨B, hB, hMatch⟩ := hF.singletons
  obtain ⟨D, hD, _, τ, hτ, _, K, hK, hReverse⟩ := F.reversible_intervals
  let d := min e.small (min D (τ / r))
  have hd : 0 < d := lt_min e.positive.2.1 (lt_min hD (div_pos hτ hr))
  have hdD : d ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hTime : r ≤ τ / d := by
    have hcap : d ≤ τ / r := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hd, mul_comm]
    exact (le_div_iff₀ hr).mp hcap
  refine ⟨d, hd, min_le_left _ _, K, hK, B, hB, ?_⟩
  intro z hSize hLeft hRight t ht y
  have hy : SmoothEnergy y := Canonical.CarrierLabels.smoothLabels c z
  obtain ⟨T, U, htT, _, _, htU, hT, hU, hBack⟩ :=
    hReverse ⟨hd, hdD⟩ hy hSize ((abs_lt.mpr ht).le.trans hTime)
  exact ⟨T, U, htT, htU, hT, hU, hBack,
    stationVary_signed F (S := S) hB hMatch hr hLeft hRight t ht⟩

end QG.Scalar.Measurements.Stations
