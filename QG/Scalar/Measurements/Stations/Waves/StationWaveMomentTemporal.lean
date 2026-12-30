import QG.Scalar.Fields.Flight.Grazing.FlightFrameSlots
import QG.Scalar.Measurements.Stations.Waves.StationWaveEquatorLog
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentDecay

/-! Individual physical slices and ordered lists suffice for the two temporal windows. -/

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

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

/-- Use the date-zero incident estimate for the actual ordered list
of factors at each mark, with the same operator on both quadratures. -/
theorem StationOpticalPair.incidentTemporal (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (F : EinsteinFlow c) (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    {n : ℕ} {K : ℝ} (D : Param → ℝ) (Y : Param → FrameOp) (q : Param → List Factor)
    (slices : ∀ θ ∈ closedBall center B.r, FlightFrameSlice B θ (D θ) (Y θ))
    (lengths : ∀ θ ∈ closedBall center B.r, (q θ).length ≤ n)
    (factors : ∀ θ ∈ closedBall center B.r, ∀ v ∈ q θ, FlightFrameFactor b K v)
    (incident : StationWaveIncidentDecay B Q l ψ (fun θ => (q θ).map (fun v _ => v))
      (fun t y => Real.log (1 + (e.lift (energyData c (B.z t.1))).1.1 y))) :
    StationTemporalEstimate B Q l ψ := by
  let p : Param × ℝ → Function3 :=
    fun t y => Real.log (1 + (e.lift (energyData c (B.z t.1))).1.1 y)
  let a : Param → List (ℝ → Factor) := fun θ => (q θ).map (fun d _ => d)
  have eq (θ) : (a θ).map (fun f => f 0) = q θ := by simp [a,Function.comp_def]
  have leading (θ hθ) : pilotGrazingLogOp (p (θ,0)) = Y θ :=
    (stationWaveEquatorLog (slices θ hθ)).symm
  obtain ⟨U,V,hU,hV,hVU⟩ := flight_frame_slots
  -- The lower series contributes only to velocity. The initial-column
  -- identity below eliminates it before applying the Ward reading.
  let G : Component → Component → Fin (0+1) → Param × ℝ → Space3 → Space3 → ℂ := 0
  obtain ⟨P,hP,ρ,hρ,price⟩ := (incident.packets F hV G).decay hU
  obtain ⟨_,_,family⟩ := A.timeFamily
  refine ⟨n,K,P,hP,ρ,hρ,?_⟩
  intro θ hθ
  obtain ⟨u,v,T,_,wave,ward⟩ := family θ hθ
  have hθ' : θ ∈ closedBall center A.large.r := by rw [A.same]; exact hθ
  let Z := stationWaveObserver B Q l ψ θ
  have read (i : ModeIndex × ℤ) (hi : i.1.type = .odd) :=
    (A.observer hθ (W θ hθ) (W₁ θ hθ') (hW θ hθ) (hW₁ θ hθ') hl.1 hl.2 hψ ward i hi (Z i)).mp rfl
  refine ⟨D θ,Y θ,u,v,T,slices θ hθ,ward,wave.columnBounds hl.1 hl.2 hψ.1.continuous Z read
    _ (lengths θ hθ) (factors θ hθ) ?_⟩
  intro i hi H hH z hz hu test
  have id := stationWaveInitialColumn F χ a U V hVU G p θ 2 (Z i) (amplitudePoint hz.1)
  dsimp only at id
  rw [eq,leading θ hθ] at id
  exact (congrArg norm id.symm).trans_le (price θ hθ i hi H hH z hz hu test)

/-- Only the length and the constants must be common to the closed ball.
The selected frame and the two approximations can depend on the mark. -/
theorem StationOpticalPair.momentTemporal (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (F : EinsteinFlow c) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    {n : ℕ} {K M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (tests : ∀ θ ∈ closedBall center B.r, ∃ (D : ℝ) (Y : FrameOp) (q : List Factor),
      FlightFrameSlice B θ D Y ∧ q.length ≤ n ∧ (∀ d ∈ q, FlightFrameFactor b K d) ∧
      StationWaveMomentTests e (B.z θ) (fun t => Q (θ,t)) b l ψ Y q M δ) :
    StationTemporalEstimate B Q l ψ := by
  classical
  choose! D Y q slices lengths factors bounds using tests
  refine A.incidentTemporal W W₁ hW hW₁ F hl hψ D Y q slices lengths factors ?_
  apply A.momentIncident W W₁ hW hW₁ F.base hLift hRadius hl hψ hM hδ
  intro θ hθ
  have eq : ((q θ).map (fun v (_ : ℝ) => v)).map (fun f => f 0) = q θ := by
    simp [Function.comp_def]
  rw [eq,← stationWaveEquatorLog (slices θ hθ)]
  exact bounds θ hθ

end QG.Scalar.Measurements.Stations
