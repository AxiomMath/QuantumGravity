import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentUnit
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentRead
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentLimit
import QG.Scalar.Measurements.Stations.Waves.StationWaveIncidentDecay

/-! From the Cartesian time moment on localized incident packets to all time tests. -/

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
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

/-- Test unit annular inputs near one carrier. The two label
sequences precede the optical radius and the angular order. -/
def StationWaveMomentTests (e : Canonical.Background x) (z₀ : Label)
    (F : QuotientPoint → QuotientPoint) (b l : ℝ) (ψ : ℝ → ℝ)
    (Y : FrameOp) (q : List Factor) (M δ : ℝ) : Prop :=
  ∀ k : ℤ, ∀ s ≥ (2:ℝ), ∀ d : Space3, ‖d‖ = 1 →
    (0 ≤ k ∨ |Records.dialCenteredFreq l k| < δ*(1+s^2)) →
    ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ ball (s^2 • d) 10 →
      let v := stationWaveUndo Y q
      let y := amplitudePoint hz.1
      ∃ w u : ℕ → Label,
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 (v y)) ∧
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (u j))) atTop
          (𝓝 (v (Complex.I • y))) ∧
        ∀ᵐ r ∂volume, r ∈ Ioo 0 b → StationWaveMomentApprox
          (fun j => flightFrameTimeMoment e z₀ F l ψ k (w j) (u j) r) (1+s^2+|(k:ℝ)|) M

theorem StationOpticalPair.momentIncident (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (V₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (hV₁ : ∀ θ hθ, StationWaveReading (V₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    {a : Param → List (ℝ → Factor)} {p : Param × ℝ → Function3}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (tests : ∀ θ ∈ closedBall center B.r,
      StationWaveMomentTests e (B.z θ) (fun t => Q (θ,t)) b l ψ
        (pilotGrazingLogOp (p (θ,0))) ((a θ).map (fun f => f 0)) M δ) :
    StationWaveIncidentDecay B Q l ψ a p := by
  obtain ⟨D,hD,price⟩ := stationWaveMomentLimit c B.spans.1 l
  refine ⟨D*M,mul_nonneg hD hM,δ,hδ,?_⟩
  intro θ hθ i hi s hs d hd sign z hz support v Z y
  let cost := (D*M) / (1+s^2+((i.1.degree:ℝ)+|(i.2:ℝ)|))^15
  rw [← div_mul_eq_mul_div]
  refine stationWaveMomentUnit (pilotGrazingLogOp (p (θ,0))) ((a θ).map (fun f => f 0))
    Z (ball (s^2 • d) 10) cost ?_ z hz support
  intro f hf unit supp
  obtain ⟨w,u,hw,hu,bounds⟩ := tests θ hθ i.2 s hs d hd sign f hf unit supp
  have hθ' : θ ∈ closedBall center A.large.r := by rw [A.same]; exact hθ
  have read (j : ℕ) := A.momentObserver hθ (V θ hθ) (V₁ θ hθ') (hV θ hθ) (hV₁ θ hθ')
    E hLift hRadius hl hψ i hi (w j) (u j)
  have hy := ((Z.continuous.tendsto _).comp hw).add
    (((Z.continuous.tendsto _).comp hu).const_smul Complex.I)
  let R := 1+s^2+|(i.2:ℝ)|
  have hR : 1 ≤ R := (le_add_of_nonneg_right (sq_nonneg s)).trans
    (le_add_of_nonneg_right (abs_nonneg _))
  let U := fun j => flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ψ i.2 (w j) (u j)
  refine le_trans (price i.1 hi hR hM
    hy (v := U) (fun j r hr a => ((read j).1 r hr a).continuous) (fun j => (read j).2) bounds) ?_
  have eq : R+(i.1.degree:ℝ) = 1+s^2+((i.1.degree:ℝ)+|(i.2:ℝ)|) := by dsimp [R]; ring
  rw [eq]

end QG.Scalar.Measurements.Stations
