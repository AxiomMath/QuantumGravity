import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageGain
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageSystems
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageRead
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageValue

/-! Angular decay of the installed physical moment from estimates of its
values against a bounded family of real time tests. -/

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
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

open private stationChangeCost_angular from QG.Scalar.Measurements.Stations.Variation.StationChangeCost

/-- The unprojected Cartesian moment tested at the sphere. The time
derivative order may be chosen independently of the angular degree. -/
def StationWaveAverageValues (e : Canonical.Background x) (z₀ : Label)
    (F : QuotientPoint → QuotientPoint) (d l : ℝ) (K : Set ℝ) (n : ℕ)
    (k : ℤ) (w z : Label) (R M : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, StationWaveTimeTest l K 1 1 n φ →
    ∀ r ∈ Ioo (0:ℝ) d, ∀ i, ∀ a : Angle,
      ‖flightFrameTimeMoment e z₀ F l φ k w z r i a.val‖ ≤ M/R^15

theorem StationOpticalPair.averageScore (A : StationOpticalPair B (2*b) ε cap O Q)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    (hbd : b < d) (hd : l+d ≤ 2*b) (n : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∀ {k : ℤ} {R M : ℝ}, 1 ≤ R →
    |(k:ℝ)| ≤ R → 0 ≤ M → ∀ w z : Label,
    StationWaveAverageValues e (B.z θ) (fun t => Q (θ,t)) d l (tsupport ψ) n k w z R M →
    ∀ m : ModeIndex, m.type = .odd → ∀ r ∈ Ioo (0:ℝ) b,
      ‖stationWaveMomentScore c m
        (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ψ k w z r)‖ ≤
        D*M / (R+(m.degree:ℝ))^15 := by
  obtain ⟨L,hL,H,hH,family⟩ := A.averageSystems hl hd (n+16)
  obtain ⟨C,hC,value⟩ := stationWaveAverageValue c
  obtain ⟨D,hD,gain⟩ := stationWaveAverageGain hl.1 hH hL B.spans.1 hbd hψ.1 hψ.2.2.1 n
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro θ hθ k R M hR hk hM w z test m hm r hr
  obtain ⟨u,v,W,ward,systems⟩ := family θ hθ
  have ha : 0 < angular m := lt_of_lt_of_le (by norm_num) (stationChangeCost_angular hm)
  have hr' : r ∈ Ioo (0:ℝ) d := Ioo_subset_Ioo_right hbd.le hr
  rw [← A.averageRead hθ E hLift hRadius hl hd hψ.1 ward hr' w z k m hm, mul_assoc D C]
  refine gain ha (systems w z m hm hψ.2.2.1) hR hk (mul_nonneg hC hM) ?_ r hr
  intro φ hφ y hy
  have hR₀ := zero_lt_one.trans_le hR
  rw [A.averageRead hθ E hLift hRadius hl hd hφ.smooth ward hy w z k m hm,mul_div_assoc]
  exact value (by positivity) (test φ hφ y hy) m hm

end QG.Scalar.Measurements.Stations
