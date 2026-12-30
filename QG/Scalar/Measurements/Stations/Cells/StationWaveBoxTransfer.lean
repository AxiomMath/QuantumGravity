import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxGain
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageSystems
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageRead
import QG.Scalar.Measurements.Stations.Variation.StationChangeCost

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l d : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ ρ : ℝ → ℝ}

open private stationChangeCost_angular from QG.Scalar.Measurements.Stations.Variation.StationChangeCost

/-- Transfer finite sharp estimates to the optical moment on the smaller radial interval. -/
theorem StationOpticalPair.boxTransfer (A : StationOpticalPair B (2*b) ε cap O Q)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    (hbd : b < d) (hd : l+d ≤ 2*b) (hρ : StationTimeCutoff (tsupport ψ) l ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {S : ℝ}, 1 ≤ S →
    ∀ {k : ℤ}, (0 ≤ k ∨ |Records.dialCenteredFreq l k| < σ*S) →
    ∃ T : Finset ℤ, ∀ θ ∈ closedBall center B.r,
    ∀ m : ModeIndex, m.type = .odd → ∀ w u : Label, ∀ {M : ℝ}, 0 ≤ M →
      let U := fun φ i r => stationWaveMomentScore c m
        (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l φ i w u r)
      (∀ r ∈ Ioo (0:ℝ) d,
        (∀ i : ℤ, ‖U ρ i r‖ ≤ M*(S+|(i:ℝ)|)^4) ∧
        ∀ i ∈ T, (0 ≤ i ∨ |Records.dialCenteredFreq l i| < δ*S) →
          ‖U ρ i r‖ ≤ M/(S+|(i:ℝ)|)^15) →
      ∀ r ∈ Ioo (0:ℝ) b, ‖U ψ k r‖ ≤ C*M / (S+|(k:ℝ)|+(m.degree:ℝ))^15 := by
  obtain ⟨R, hR, H, hH, family⟩ := A.averageSystems hl hd 37
  obtain ⟨σ, hσ, C, hC, gain⟩ :=
    stationWaveBoxGain hl.1 hH hR B.spans.1 hbd hδ hψ.1 hψ.2.2.1 hρ
  refine ⟨σ, hσ, C, hC, ?_⟩
  intro S hS k hk
  obtain ⟨T, transfer⟩ := gain hS hk
  refine ⟨T, ?_⟩
  intro θ hθ m hm w u M hM U bound r hr
  obtain ⟨v₁, v₂, W, ward, systems⟩ := family θ hθ
  have hAng : 0 < angular m := lt_of_lt_of_le (by norm_num) (stationChangeCost_angular hm)
  let Y (q : QuotientPoint) := (W w m q : ℂ) + Complex.I * (W u m q : ℂ)
  have hRead {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ℤ)
      {s : ℝ} (hs : s ∈ Ioo (0:ℝ) d) : stationWaveAverage l i Y φ s = U φ i s :=
    A.averageRead hθ E hLift hRadius hl hd hφ ward hs w u i m hm
  have hr' : r ∈ Ioo (0:ℝ) d := Ioo_subset_Ioo_right hbd.le hr
  rw [← hRead hψ.1 k hr']
  refine transfer (Y := Y) hAng (systems w u m hm hψ.2.2.1) hM (fun s hs => ?_) r hr
  simpa only [hRead hρ.1 _ hs] using bound s hs

end QG.Scalar.Measurements.Stations
