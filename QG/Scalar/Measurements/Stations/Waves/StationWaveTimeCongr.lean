import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn
import QG.Scalar.Measurements.Stations.Waves.StationWaveCover
import QG.Scalar.Fields.Flight.Optics.FlightOpticalLoad
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! The time column on the physical radial interval is independent of the Ward chart. -/

noncomputable section

open Set Metric MeasureTheory
open scoped Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

theorem StationOpticalPair.timeCongr (A : StationOpticalPair B (2*b) ε cap O Q)
    (hθ : θ ∈ closedBall p B.r) {l : ℝ} (hl : 0 < l) (hd : l < b)
    {J : Set ℝ} {ψ : ℝ → ℝ} (hψ : StationTimeCutoff J l ψ)
    {u v u' v' : QuotientPoint → ℝ} {W W' : Label → ModeIndex → QuotientPoint → ℝ}
    (h : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W)
    (h' : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u' v' W')
    (w : Label) {m : ModeIndex} (hm : m.type = .odd) (n : ℤ) :
    (Ioc (0:ℝ) b).indicator (stationWaveTimeColumn l ψ (W w m) n) =
      (Ioc (0:ℝ) b).indicator (stationWaveTimeColumn l ψ (W' w m) n) := by
  obtain ⟨_,hCompact,hSupport,_,_⟩ := hψ
  obtain ⟨ρ,hρ,hρOne⟩ := stationWaveWindow (b := l+b) (d := 2*b)
    (by linarith only [hd]) hCompact hSupport
  have hb : 0 < b := hl.trans hd
  have hε : 2*b < ε := by linarith only [hb,A.lengths.2]
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ (B.covers hθ)] at hSlice
  obtain ⟨S⟩ := hSlice
  have hLoad := flight_optical_load S (neg_lt_zero.mpr hb) hε h h' hρ w hm
  funext r
  by_cases hr : r ∈ Ioc (0:ℝ) b
  · simp only [indicator_of_mem hr, stationWaveTimeColumn]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hl.le] at hs
    by_cases ht : s ∈ tsupport ψ
    · have hOne : ρ (s,r) = 1 :=
        (hρOne (s,r) ht hr.1.le (add_le_add hs.2 hr.2)).eq_of_nhds
      have hEqual : W w m (s,r) = W' w m (s,r) := by
        simpa only [stationWaveLoad, ite_eq_left hr.1, hOne, one_mul] using congrFun hLoad (s,r)
      simp only [hEqual]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  · simp only [indicator_of_notMem hr]

end QG.Scalar.Measurements.Stations
