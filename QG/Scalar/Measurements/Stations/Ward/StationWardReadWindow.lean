import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEven
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn

/-! Equality of the local Ward readings on a time slice of the station window. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}

/-- The cutoff places each positive-radius time germ strictly inside the
Ward chart, so the localized columns agree at every frequency. -/
theorem StationRankCone.MasterRead.window {C : StationRankCone D B θ u v H}
    {w : Label} {Z : ModeIndex → QuotientPoint → ℝ}
    (hZ : C.MasterRead (amplitude c.hbar w) Z)
    {ψ : QuotientPoint → ℝ} {T h : ℝ} (cut : StationWaveWindow 0 T h ψ)
    (hb : h < b) (i : ModeIndex) {r : ℝ} (hr : 0 < r) :
    let Y := flightFrameWardRead C (faceWardVariation (C.P.realize hχ C.hz) w) i
    (∀ t : ℝ, (t,r) ∈ tsupport ψ → (fun s => Z i (s,r)) =ᶠ[𝓝 t] (fun s => Y (s,r))) ∧
    ∀ k : ℤ, stationWaveTimeColumn T (fun t => ψ (t,r)) (Z i) k r =
      stationWaveTimeColumn T (fun t => ψ (t,r)) Y k r := by
  let Y := flightFrameWardRead C (faceWardVariation (C.P.realize hχ C.hz) w) i
  have hGerm (t : ℝ) (ht : (t,r) ∈ tsupport ψ) :
      (fun s => Z i (s,r)) =ᶠ[𝓝 t] (fun s => Y (s,r)) := by
    obtain ⟨ht₀, _, htr⟩ := cut.support (t,r) ht
    have hSum : ContinuousAt (fun s : ℝ => s + r) t :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [lt_mem_nhds ht₀, hSum.eventually (gt_mem_nhds (htr.trans hb))] with s hs hsr
    exact flight_frame_ward_read hZ i (s,r) hs.le hsr.le hr
  refine ⟨hGerm, fun k => ?_⟩
  change _ = stationWaveTimeColumn T (fun t => ψ (t,r)) Y k r
  unfold stationWaveTimeColumn
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : (t,r) ∈ tsupport ψ
  · simp only [(hGerm t ht).eq_of_nhds]
  · simp only [image_eq_zero_of_notMem_tsupport ht, zero_mul, Complex.ofReal_zero]

end QG.Scalar.Measurements.Stations
