import QG.Scalar.Fields.Flight.Instruments.FlightCompactOperators
import QG.Scalar.Measurements.Stations.Recovery.StationBandRead

/-! Strong precompactness of logical operators lifted by the band decoder. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Shares Canonical.StationRows QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The decoder lifts the compact logical operator ball to a strongly precompact family. -/
theorem flight_band_compact {N : ℕ} {k : Scale N} {M : Mask} {C : Encoder}
    (R : StationBandRead C k M) :
    FlightCompactOperators (R.split.left.pull '' {X : Op (Logical k) | ‖X‖ ≤ 1}) := by
  refine FlightCompactOperators.idle R.split ?_
  refine ⟨⟨1, zero_le_one, fun _ hX => hX⟩, ?_⟩
  intro f hf
  let linearize : Op (Logical k) ≃ₗ[ℂ] ((Logical k).E →ₗ[ℂ] (Logical k).E) :=
    LinearMap.toContinuousLinearMap.symm
  let _ : FiniteDimensional ℂ (Op (Logical k)) :=
    FiniteDimensional.of_injective linearize.toLinearMap linearize.injective
  let _ : ProperSpace (Op (Logical k)) := FiniteDimensional.proper ℂ _
  have hCompact := isCompact_closedBall (0 : Op (Logical k)) 1
  have hBall (n : ℕ) : f n ∈ Metric.closedBall (0 : Op (Logical k)) 1 :=
    mem_closedBall_zero_iff.mpr (hf n)
  obtain ⟨X, _, σ, hσ, hLim⟩ := hCompact.tendsto_subseq hBall
  exact ⟨X, σ, hσ, fun v =>
    ((ContinuousLinearMap.apply ℂ (Logical k).E v).continuous.tendsto X).comp hLim⟩

end QG.Scalar.Fields
