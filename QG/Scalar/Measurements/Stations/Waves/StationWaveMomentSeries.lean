import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeFamily
import QG.Scalar.Measurements.Stations.Waves.StationWaveTestSeries
import QG.Scalar.Measurements.Stations.Waves.StationWaveCover
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMoment

/-! Fourier transfer from a fixed optical time cutoff to a supported test. -/

noncomputable section

open Set Metric

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center}

theorem StationOpticalPair.testSeries (A : StationOpticalPair B (2*b) ε cap O Q)
    (hθ : θ ∈ closedBall center B.r)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) {d : ℝ} (hd : l+d ≤ 2*b) {K : Set ℝ} (hK : K ⊆ Ioo 0 l)
    {ρ : ℝ → ℝ} (hρ : StationTimeCutoff K l ρ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hs : tsupport φ ⊆ K)
    (hSum : Summable (fun j : ℤ => ‖fourierCoeffOn hl.1 (fun t => (φ t : ℂ)) j‖))
    {r : ℝ} (hr : r ∈ Ioo 0 d) (w z : Label) (k : ℤ) (i : Axis) (a : Angle) :
    let U := fun χ n => flightFrameTimeMoment e (B.z θ) (fun s => Q (θ,s)) l χ n w z r i a.val
    HasSum (fun j : ℤ => fourierCoeffOn hl.1 (fun t => (φ t : ℂ)) j * U ρ (k+j)) (U φ k) := by
  intro U
  obtain ⟨_, _, hFamily⟩ := A.timeFamily
  obtain ⟨u, v, W, _, _, ward⟩ := hFamily θ hθ
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ (B.covers hθ)] at hSlice
  obtain ⟨S⟩ := hSlice
  have hε : 2*b < ε := by linarith only [B.spans.1, A.lengths.2]
  have hlε : l < ε := hl.2.trans (by linarith only [B.spans.1, hε])
  have hrε : r ∈ stationOpticalInterval ε :=
    ⟨(neg_lt_zero.mpr S.width).trans hr.1, by linarith only [hl.1, hd, hr.2, hε]⟩
  let R := fun j => flightFrameTimeRay e (B.z θ) (fun s => Q (θ,s)) j r
  have hStrip := flight_frame_time_strip ward S E hLift hRadius hrε
  have hMap : MapsTo (fun t : ℝ => (t, a.val)) (Icc 0 l)
      (Ioo (-ε) ε ×ˢ (univ : Set Space3)) := fun _ ht =>
    ⟨⟨(neg_lt_zero.mpr S.width).trans_le ht.1, ht.2.trans_lt hlε⟩, mem_univ _⟩
  have hRay (j : Label) : ContinuousOn (fun t => R j t i a.val) (Icc 0 l) :=
    (hStrip j i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hMap
  let g := fun t => (R w t i a.val : ℂ) + Complex.I * (R z t i a.val : ℂ)
  have hg : ContinuousOn g (Icc 0 l) :=
    (Complex.continuous_ofReal.comp_continuousOn (hRay w)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hRay z)))
  have hφZero (t : ℝ) (ht : t ∉ K) : φ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hs h))
  have hEnd : φ 0 = φ l := by
    rw [hφZero 0 (fun ht => (lt_irrefl 0) (hK ht).1),
      hφZero l (fun ht => (lt_irrefl l) (hK ht).2)]
  have hTransfer := stationWaveTestSeries hl.1 (f := fun t => g t * (ρ t : ℂ))
    (hg.mul (Complex.continuous_ofReal.comp hρ.1.continuous).continuousOn) hφ hEnd hSum k
  have hRead : (∫ t in (0:ℝ)..l, g t * (ρ t : ℂ) * (φ t : ℂ) *
      (fourier k (t : AddCircle l) : ℂ)) = U φ k := by
    dsimp only [U, flightFrameTimeMoment, flightFrameTimeMix]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ K
    · have hOne : ρ t = 1 := (hρ.2.2.2.2 t ht).eq_of_nhds
      simp only [g, R, hOne, Complex.ofReal_one, mul_one]
    · simp only [hφZero t ht, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [hRead] at hTransfer
  exact hTransfer

end QG.Scalar.Measurements.Stations
