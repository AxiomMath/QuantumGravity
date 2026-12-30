import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageTemporal
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentSeries
import QG.Scalar.Measurements.Stations.Waves.StationWaveTestSum
import QG.Scalar.Measurements.Stations.Waves.StationWaveTestFinite

/-! A single physical time cutoff on the optical rectangle suffices.
Only a finite set of the shifted Fourier indices needs the sharp rate. -/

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

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

/-- Raw moment test on one larger cutoff. Use one pair of sequences
for any prescribed finite collection of excluded frequencies. -/
def StationWaveFixedTests (e : Canonical.Background x) (z₀ : Label)
    (F : QuotientPoint → QuotientPoint) (d l : ℝ) (ρ : ℝ → ℝ) (p : ℕ)
    (Y : FrameOp) (q : List Factor) (M δ : ℝ) : Prop :=
  ∀ s ≥ (2:ℝ), ∀ a : Space3, ‖a‖ = 1 →
    ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      let v := stationWaveUndo Y q
      let y := amplitudePoint hz.1
      ∀ T : Finset ℤ, ∃ w u : ℕ → Label,
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 (v y)) ∧
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (u j))) atTop
          (𝓝 (v (Complex.I • y))) ∧
        ∀ η > (0:ℝ), ∀ᶠ j in atTop, ∀ r ∈ Ioo (0:ℝ) d, ∀ i, ∀ x : Angle,
          let U := fun k => flightFrameTimeMoment e z₀ F l ρ k (w j) (u j) r i x.val
          (∀ k : ℤ, ‖U k‖ ≤ (M+η)*(1+s^2+|(k:ℝ)|)^p) ∧
          ∀ k ∈ T, (0 ≤ k ∨ |Records.dialCenteredFreq l k| < δ*(1+s^2)) →
            ‖U k‖ ≤ (M+η)/(1+s^2+|(k:ℝ)|)^15

variable {ρ : ℝ → ℝ}
open private stationWaveRealCutoff from QG.Scalar.Measurements.Stations.Waves.StationWaveCover

/-- Expand each normalized test against the larger cutoff. A single
polynomial order for the remaining frequencies fixes the test order. -/
theorem StationOpticalPair.fixedAverage (A : StationOpticalPair B (2*b) ε cap O Q)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ) (hd : l+d ≤ 2*b)
    (hρ : StationTimeCutoff (tsupport ψ) l ρ)
    (p : ℕ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ L ≥ (0:ℝ), ∃ σ > (0:ℝ), ∀ θ ∈ closedBall center B.r, ∀ {Y : FrameOp} {q : List Factor},
      StationWaveFixedTests e (B.z θ) (fun t => Q (θ,t)) d l ρ p Y q M δ →
      StationWaveAverageTests e (B.z θ) (fun t => Q (θ,t)) d l (tsupport ψ) (p+15+2) Y q L σ := by
  obtain ⟨C,hC,cost⟩ := stationWaveTestSum hl.1 (p+15)
  obtain ⟨σ,hσ,H,hH,finite⟩ := stationWaveTestFinite hl.1 hδ p
  refine ⟨H*C*M,by positivity,σ,hσ,?_⟩
  intro θ hθ Y q tests k s hₛ a ha sign z hz unit support v y
  have hS : 1 ≤ 1+s^2 := le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨T,budget⟩ := finite hS sign
  obtain ⟨w,u,hw,hu,price⟩ := tests s hₛ a ha z hz unit support T
  refine ⟨w,u,hw,hu,?_⟩
  intro η hη
  let ε₀ := η/(1+H*C)
  have hε₀ : 0 < ε₀ := div_pos hη (by positivity)
  have hCost : H*C*(M+ε₀) ≤ H*C*M+η := by
    rw [mul_add]
    refine add_le_add_right ?_ _
    unfold ε₀
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < 1+H*C)).mpr (by nlinarith only [hη])
  filter_upwards [price ε₀ hε₀] with j hj φ hφ r hr i x
  obtain ⟨rough,sharp⟩ := hj r hr i x
  let U := fun k => flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ρ k (w j) (u j) r i x.val
  have bound := budget (add_nonneg hM hε₀.le) (u := fun n => ‖U n‖) rough sharp
  obtain ⟨sums,weighted,total⟩ := cost hψ.2.2.1 hφ
  have series := A.testSeries hθ E hLift hRadius hl hd hψ.2.2.1 hρ hφ.smooth.continuous
    hφ.support sums hr (w j) (u j) k i x
  let R := 1+s^2+|(k:ℝ)|
  have hR : 0 < R := by unfold R; positivity
  refine (stationWaveFixedSum (M := H*(M+ε₀)/R^15) (v := U) (k := k) (by positivity)
    series weighted total bound).trans ?_
  calc
    _ = H*C*(M+ε₀)/R^15 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hCost (by positivity)

/-- Shrink a physical cutoff inside its plateau on the prescribed compact dates. -/
theorem StationTimeCutoff.inside (hρ : StationTimeCutoff J l ρ) (hJ : IsCompact J) :
    ∃ ψ, StationTimeCutoff J l ψ ∧ StationTimeCutoff (tsupport ψ) l ρ := by
  let U := Ioo (0:ℝ) l ∩ interior {t | ρ t = 1}
  have hSub : J ⊆ U := by
    intro t ht
    have he := hρ.2.2.2.2 t ht
    exact ⟨hρ.2.2.1 (subset_tsupport ρ (he.eq_of_nhds.trans_ne one_ne_zero)),
      mem_interior_iff_mem_nhds.mpr he⟩
  obtain ⟨ψ,smooth,compact,support,size,one⟩ := stationWaveRealCutoff hJ
    (isOpen_Ioo.inter isOpen_interior) hSub
  have hψ : StationTimeCutoff J l ψ :=
    ⟨smooth,compact,support.trans inter_subset_left,size,one⟩
  have larger : StationTimeCutoff (tsupport ψ) l ρ :=
    ⟨hρ.1,hρ.2.1,hρ.2.2.1,hρ.2.2.2.1,
      fun t ht => mem_interior_iff_mem_nhds.mp (support ht).2⟩
  exact ⟨ψ,hψ,larger⟩

/-- One enlarged physical cutoff and a polynomial bound suffice for
both installed switch and launch windows. -/
theorem StationOpticalPair.fixedTemporal (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (F : EinsteinFlow c) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hJ : IsCompact J) (hl : l ∈ Ioo 0 b) (hρ : StationTimeCutoff J l ρ)
    (hbd : b < d) (hd : l+d ≤ 2*b)
    {p N : ℕ} {K M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (tests : ∀ θ ∈ closedBall center B.r, ∃ (D : ℝ) (Y : FrameOp) (q : List Factor),
      FlightFrameSlice B θ D Y ∧ q.length ≤ N ∧ (∀ v ∈ q, FlightFrameFactor b K v) ∧
      StationWaveFixedTests e (B.z θ) (fun t => Q (θ,t)) d l ρ p Y q M δ) :
    ∃ ψ, StationTimeCutoff J l ψ ∧ StationTemporalEstimate B Q l ψ := by
  obtain ⟨ψ,hψ,larger⟩ := StationTimeCutoff.inside hρ hJ
  obtain ⟨L,hL,σ,hσ,convert⟩ := A.fixedAverage F.base hLift hRadius hl hψ hd larger p hM hδ
  refine ⟨ψ,hψ,?_⟩
  refine A.averageTemporal W W₁ hW hW₁ F hLift hRadius hl hψ hbd hd (N := N) (K := K)
    (n := p+15+2) hL hσ ?_
  intro θ hθ
  obtain ⟨D,Y,q,hY,hq,hg,hTest⟩ := tests θ hθ
  exact ⟨D,Y,q,hY,hq,hg,convert θ hθ hTest⟩

end QG.Scalar.Measurements.Stations
