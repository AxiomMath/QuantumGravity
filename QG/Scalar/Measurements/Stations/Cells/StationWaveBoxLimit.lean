import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentRead
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageLimit
import QG.Scalar.Measurements.Stations.Waves.StationWaveApprox

/-! Pass a uniform bound on projected label values to the optical observer. -/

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
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {center : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

attribute [local instance] flightFrameTopology

open private stationWave_label_dense from QG.Scalar.Measurements.Stations.Waves.StationWaveApprox

theorem StationOpticalPair.boxLimit (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ) :
    ∃ D ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∀ i : ModeIndex × ℤ, i.1.type = .odd →
      ∀ {M R : ℝ}, 0 ≤ M → 1 ≤ R → ∀ x y : amplitudeSpace,
      (∀ w u : ℕ → Label,
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 x) →
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (u j))) atTop (𝓝 y) →
        ∀ᶠ j in atTop, ∀ r ∈ Ioo (0:ℝ) b,
          ‖stationWaveMomentScore c i.1
            (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ψ i.2 (w j) (u j) r)‖ ≤
            M/R^15) →
      let Z := stationWaveObserver B Q l ψ θ i
      ‖Z x + Complex.I • Z y‖ ≤ D * M / R^15 := by
  obtain ⟨D, hD, price⟩ := stationWaveAverageLimit (l := l) (C := 1) B.spans.1 zero_le_one
  refine ⟨D, hD, ?_⟩
  intro θ hθ i hi M R hM hR x y bounds Z
  let G (w : Label) := amplitudePoint (amplitude_valid c.quantum w)
  have hSeq (a : amplitudeSpace) : ∃ w : ℕ → Label, Tendsto (fun j => G (w j)) atTop (𝓝 a) := by
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (stationWave_label_dense c a)
    have hPreimage (j : ℕ) : ∃ w : Label, G w = s j := hs j
    choose w hw using hPreimage
    exact ⟨w, by simpa only [hw] using hlim⟩
  obtain ⟨w, hw⟩ := hSeq x
  obtain ⟨u, hu⟩ := hSeq y
  have hθ' : θ ∈ closedBall center A.large.r := by rwa [A.same]
  have read (j : ℕ) := A.momentObserver hθ (W θ hθ) (W₁ θ hθ') (hW θ hθ) (hW₁ θ hθ')
    E hLift hRadius hl hψ i hi (w j) (u j)
  have hLimit := ((Z.continuous.tendsto x).comp hw).add
    (((Z.continuous.tendsto y).comp hu).const_smul Complex.I)
  let V := fun j r => stationWaveMomentScore c i.1
    (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ψ i.2 (w j) (u j) r)
  refine price hM hR hLimit (v := V) (fun j => (read j).2) ?_
  intro η hη
  have hDenom : 0 ≤ R^15 := pow_nonneg (zero_le_one.trans hR) _
  filter_upwards [bounds w u hw hu] with j hj r hr
  simpa only [one_mul] using (hj r hr).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hη.le) hDenom)

end QG.Scalar.Measurements.Stations
