import QG.Scalar.Measurements.Stations.Waves.StationWaveSharpTests
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxGrid
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxTransfer
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxScore

/-! Joint time and angular bounds on arbitrary label approximations
from the one-frequency Cartesian tests. -/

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

variable {ρ : ℝ → ℝ}

/-- On the actual inverse frame, use the outer reading to obtain a
uniform frequency bound and move each separate sharp approximation
to the prescribed label sequences. -/
theorem StationOpticalPair.projectedScore (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    (hbd : b < d) (hd : l+d ≤ 2*b) (hρ : StationTimeCutoff (tsupport ψ) l ρ)
    (N : ℕ) (K H : ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ L ≥ (0:ℝ), ∃ σ > (0:ℝ), ∀ θ ∈ closedBall center B.r,
      ∀ {D : ℝ} {Y : FrameOp} {q : List Factor},
      FlightFrameSlice B θ D Y → q.length ≤ N → (∀ v ∈ q, FlightFrameFactor b K v) →
      StationWaveProjectedTests e (B.z θ) (fun t => Q (θ,t)) d l ρ Y q M δ H →
      ∀ m : ModeIndex, m.type = .odd → ∀ k : ℤ, ∀ s ≥ (2:ℝ), ∀ a : Space3, ‖a‖ = 1 →
      (0 ≤ k ∨ |Records.dialCenteredFreq l k| < σ*(1+s^2)) →
      ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
        let v := stationWaveUndo Y q
        let y := amplitudePoint hz.1
        ∀ w u : ℕ → Label,
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 (v y)) →
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (u j))) atTop
          (𝓝 (v (Complex.I • y))) →
        ∀ᶠ j in atTop, ∀ r ∈ Ioo 0 b,
          ‖stationWaveMomentScore c m
            (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ψ k (w j) (u j) r)‖ ≤
            L / (1+s^2+|(k:ℝ)|+(m.degree:ℝ))^15 := by
  obtain ⟨d₀,hb₀,h₀⟩ := exists_between hbd
  have hb := B.spans.1
  have hτ : 0 < τ := (by positivity : 0 < 4*b).trans A.time
  have hld : l+d₀ < 2*b := (add_lt_add_right h₀ l).trans_le hd
  obtain ⟨R,hR,undo⟩ := stationWaveUndoBound B hτ E hLift hRadius N K
  obtain ⟨L,hL,box⟩ := A.boxScore W₁ hW₁ E hLift hRadius hl (hb.trans hb₀) hld hρ
  obtain ⟨U,hU,grid⟩ := stationWaveBoxGrid (c := c) hR hL hM H
  obtain ⟨σ,hσ,T,hT,transfer⟩ := A.boxTransfer E hLift hRadius hl hψ hb₀ hld.le hρ hδ
  refine ⟨T*U,mul_nonneg hT hU,σ,hσ,?_⟩
  intro θ hθ D Y q hY hN hq sharp m hm k s hs a ha sign z hz unit support v y w u hw hu
  have hS : 1 ≤ 1+s^2 := le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨I,gain⟩ := transfer hS sign
  have hy : ‖y‖ = 1 := (ampLp_norm hz.1).trans unit
  have hI : ‖Complex.I • y‖ = 1 := by rw [norm_smul,Complex.norm_I,hy,one_mul]
  have budget {x : amplitudeSpace} (hx : ‖x‖ = 1) : ‖v x‖ ≤ R :=
    (undo θ hθ hY hN hq x).trans_eq (by rw [hx,mul_one])
  let f := fun i r w u => stationWaveMomentScore c m
    (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ρ i w u r)
  let excluded := fun i => 0 ≤ i ∨ |Records.dialCenteredFreq l i| < δ*(1+s^2)
  have uniform := grid (d := d₀) hS I excluded f (budget hy) (budget hI) (box θ hθ m hm)
  refine Eventually.mono (uniform ?_ hw hu) (fun j hj => gain θ hθ m hm (w j) (u j) hU hj)
  intro i _ hi high
  filter_upwards [sharp m hm i s hs a ha hi high z hz unit support] with r hr inside
  exact hr (Ioo_subset_Ioo_right h₀.le inside)

/-- The unprojected Cartesian bound pays for all odd modes. -/
theorem StationOpticalPair.sharpScore (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    (hbd : b < d) (hd : l+d ≤ 2*b) (hρ : StationTimeCutoff (tsupport ψ) l ρ)
    (N : ℕ) (K H : ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ L ≥ (0:ℝ), ∃ σ > (0:ℝ), ∀ θ ∈ closedBall center B.r,
      ∀ {D : ℝ} {Y : FrameOp} {q : List Factor},
      FlightFrameSlice B θ D Y → q.length ≤ N → (∀ v ∈ q, FlightFrameFactor b K v) →
      StationWaveSharpTests e (B.z θ) (fun t => Q (θ,t)) d l ρ Y q M δ H →
      ∀ m : ModeIndex, m.type = .odd → ∀ k : ℤ, ∀ s ≥ (2:ℝ), ∀ a : Space3, ‖a‖ = 1 →
      (0 ≤ k ∨ |Records.dialCenteredFreq l k| < σ*(1+s^2)) →
      ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
        let v := stationWaveUndo Y q
        let y := amplitudePoint hz.1
        ∀ w u : ℕ → Label,
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 (v y)) →
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (u j))) atTop
          (𝓝 (v (Complex.I • y))) →
        ∀ᶠ j in atTop, ∀ r ∈ Ioo 0 b,
          ‖stationWaveMomentScore c m
            (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ψ k (w j) (u j) r)‖ ≤
            L / (1+s^2+|(k:ℝ)|+(m.degree:ℝ))^15 := by
  obtain ⟨P,hP,project⟩ := stationWaveProjectSharp c
  obtain ⟨L,hL,σ,hσ,score⟩ := A.projectedScore W₁ hW₁ E hLift hRadius hl hψ hbd hd hρ
    N K H (mul_nonneg hP hM) hδ
  refine ⟨L,hL,σ,hσ,?_⟩
  intro θ hθ D Y q hY hN hq test
  exact score θ hθ hY hN hq (project hM test)

end QG.Scalar.Measurements.Stations
