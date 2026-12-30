import QG.Scalar.Measurements.Stations.Waves.StationWaveAverage
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentRead

/-! Read the complex time average on the larger optical rectangle. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {ψ : ℝ → ℝ}

theorem StationOpticalPair.averageRead (A : StationOpticalPair B (2*b) ε cap O Q)
    (hθ : θ ∈ closedBall center B.r)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) {d : ℝ} (hd : l+d ≤ 2*b) (hψ : ContDiff ℝ ∞ ψ)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (ward : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W)
    {r : ℝ} (hr : r ∈ Ioo 0 d) (w z : Label) (k : ℤ) (m : ModeIndex) (hm : m.type = .odd) :
    let V := flightFrameTimeMoment e (B.z θ) (fun s => Q (θ,s)) l ψ k w z r
    let Y := fun p => (W w m p : ℂ) + Complex.I * (W z m p : ℂ)
    stationWaveAverage l k Y ψ r = stationWaveMomentScore c m V := by
  intro V Y
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ (B.covers hθ)] at hSlice
  obtain ⟨S⟩ := hSlice
  have hε : 2*b < ε := by linarith only [B.spans.1, A.lengths.2]
  have hlε : l < ε := hl.2.trans (by linarith only [B.spans.1, hε])
  have hrε : r ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr S.width).trans hr.1, by linarith only [hl.1, hd, hr.2, hε]⟩
  let R := fun j => flightFrameTimeRay e (B.z θ) (fun s => Q (θ,s)) j r
  let U := flightFrameTimeMix l ψ k (R w) (R z)
  have hStrip := flight_frame_time_strip ward S E hLift hRadius hrε
  have hMix := (flight_frame_time_average hl.1 hlε hψ k
    (v := R w) (w := R z) (hStrip w) (hStrip z)).1
  unfold stationWaveAverage stationWaveMomentScore
  refine Eq.trans ?_ (congrArg ((flightFrameTimeWeight c m : ℂ) * ·)
    (flight_frame_time_fubini hl.1 (v := U) hMix m))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hl.1.le] at ht
  have htε : t ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr S.width).trans_le ht.1, ht.2.trans_lt hlε⟩
  have hStart : -b < t := (neg_lt_zero.mpr B.spans.1).trans_le ht.1
  have hCone : t+r < 2*b := (add_lt_add_of_le_of_lt ht.2 hr.2).trans_le hd
  have hContinuous (j : Label) (i : Axis) : Continuous (R j t i) := by
    have hc := (hStrip j i).continuousOn
    refine continuous_iff_continuousAt.mpr fun a => ?_
    exact (hc.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t,a) ∈ Ioo (-ε) ε ×ˢ (univ : Set Space3) from ⟨htε, mem_univ a⟩))).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have read (j : Label) := flight_frame_time_read ward S E hLift hRadius j m hm
    (p := (t,r)) hStart hCone hr.1 ⟨htε, hrε⟩
  dsimp only [Y]
  rw [read w, read z]
  exact flight_frame_time_pair m (hContinuous w) (hContinuous z) (flightFrameTimeWeight c m)
    (ψ t : ℂ) (fourier k (t : AddCircle l))

end QG.Scalar.Measurements.Stations
