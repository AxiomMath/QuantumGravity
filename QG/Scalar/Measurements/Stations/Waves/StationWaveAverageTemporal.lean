import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageScore
import QG.Scalar.Measurements.Stations.Waves.StationWaveAverageLimit
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentTemporal

/-! The installed temporal windows from Cartesian values on a slightly
wider rectangle, tested at a finite order in the time variable. -/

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

/-- Use one pair of approximating label sequences for the bounded
family of time tests. The radius extends strictly beyond b. -/
def StationWaveAverageTests (e : Canonical.Background x) (z₀ : Label)
    (F : QuotientPoint → QuotientPoint) (d l : ℝ) (K : Set ℝ) (n : ℕ)
    (Y : FrameOp) (q : List Factor) (M δ : ℝ) : Prop :=
  ∀ k : ℤ, ∀ s ≥ (2:ℝ), ∀ a : Space3, ‖a‖ = 1 →
    (0 ≤ k ∨ |Records.dialCenteredFreq l k| < δ*(1+s^2)) →
    ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      let v := stationWaveUndo Y q
      let y := amplitudePoint hz.1
      ∃ w u : ℕ → Label,
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 (v y)) ∧
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (u j))) atTop
          (𝓝 (v (Complex.I • y))) ∧
        ∀ η > (0:ℝ), ∀ᶠ j in atTop, StationWaveAverageValues e z₀ F d l K n k
          (w j) (u j) (1+s^2+|(k:ℝ)|) (M+η)

theorem StationOpticalPair.averageIncident (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    (hbd : b < d) (hd : l+d ≤ 2*b)
    {a : Param → List (ℝ → Factor)} {p : Param × ℝ → Function3}
    {n : ℕ} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (tests : ∀ θ ∈ closedBall center B.r,
      StationWaveAverageTests e (B.z θ) (fun t => Q (θ,t)) d l (tsupport ψ) n
        (pilotGrazingLogOp (p (θ,0))) ((a θ).map (fun f => f 0)) M δ) :
    StationWaveIncidentDecay B Q l ψ a p := by
  obtain ⟨L,hL,score⟩ := A.averageScore E hLift hRadius hl hψ hbd hd n
  obtain ⟨D,hD,price⟩ := stationWaveAverageLimit (l := l) B.spans.1 hL
  refine ⟨D*M,mul_nonneg hD hM,δ,hδ,?_⟩
  intro θ hθ i hi s hs x hx sign z hz supp v Z y
  let R := 1+s^2+|(i.2:ℝ)|
  have hR : 1 ≤ R := (le_add_of_nonneg_right (sq_nonneg s)).trans
    (le_add_of_nonneg_right (abs_nonneg _))
  have hk : |(i.2:ℝ)| ≤ R := le_add_of_nonneg_left (by positivity)
  have he : R+(i.1.degree:ℝ) = 1+s^2+((i.1.degree:ℝ)+|(i.2:ℝ)|) := by unfold R; ring
  rw [← div_mul_eq_mul_div,← he]
  refine stationWaveMomentUnit (pilotGrazingLogOp (p (θ,0))) ((a θ).map (fun f => f 0))
    Z (ball (s^2 • x) 10) _ ?_ z hz supp
  intro f hf unit support
  obtain ⟨w,u,hw,hu,bounds⟩ := tests θ hθ i.2 s hs x hx sign f hf unit support
  have hθ' : θ ∈ closedBall center A.large.r := by rw [A.same]; exact hθ
  have read (j : ℕ) := A.momentObserver hθ (W θ hθ) (W₁ θ hθ') (hW θ hθ) (hW₁ θ hθ')
    E hLift hRadius hl hψ i hi (w j) (u j)
  have hy := ((Z.continuous.tendsto _).comp hw).add
    (((Z.continuous.tendsto _).comp hu).const_smul Complex.I)
  let V := fun j r => stationWaveMomentScore c i.1
    (flightFrameTimeMoment e (B.z θ) (fun t => Q (θ,t)) l ψ i.2 (w j) (u j) r)
  refine price hM (hR.trans (le_add_of_nonneg_right (Nat.cast_nonneg i.1.degree))) hy
    (v := V) (fun j => (read j).2) ?_
  intro η hη
  filter_upwards [bounds η hη] with j hj
  exact score θ hθ hR hk (add_nonneg hM hη.le) _ _ hj i.1 hi

/-- The Cartesian value test suffices with one common list length,
factor bound, test order, frequency margin and constant before the mark. -/
theorem StationOpticalPair.averageTemporal (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (F : EinsteinFlow c) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hl : l ∈ Ioo 0 b) (hψ : StationTimeCutoff J l ψ)
    (hbd : b < d) (hd : l+d ≤ 2*b)
    {n N : ℕ} {K M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (tests : ∀ θ ∈ closedBall center B.r, ∃ (D : ℝ) (Y : FrameOp) (q : List Factor),
      FlightFrameSlice B θ D Y ∧ q.length ≤ N ∧ (∀ v ∈ q, FlightFrameFactor b K v) ∧
      StationWaveAverageTests e (B.z θ) (fun t => Q (θ,t)) d l (tsupport ψ) n Y q M δ) :
    StationTemporalEstimate B Q l ψ := by
  classical
  choose! D Y q slices lengths factors bounds using tests
  refine A.incidentTemporal W W₁ hW hW₁ F hl hψ D Y q slices lengths factors ?_
  apply A.averageIncident W W₁ hW hW₁ F.base hLift hRadius hl hψ hbd hd (n := n) hM hδ
  intro θ hθ
  have eq : ((q θ).map (fun v (_ : ℝ) => v)).map (fun f => f 0) = q θ := by
    simp [Function.comp_def]
  rw [eq,← stationWaveEquatorLog (slices θ hθ)]
  exact bounds θ hθ

end QG.Scalar.Measurements.Stations
