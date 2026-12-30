import QG.Scalar.Measurements.Stations.Waves.StationWaveSharpScore
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxLimit
import QG.Scalar.Measurements.Stations.Waves.StationWaveFixedTemporal

/-! Installed launch and switch windows from the excluded frequencies
of one cutoff, with the outer reading paying for all other frequencies. -/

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

/-- The physical calculation can choose the two approximations anew at
each excluded frequency and almost every radius. Its lower threshold
may depend on the box and the cutoff, uniformly over the closed ball. -/
theorem StationOpticalPair.projectedTemporal (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (F : EinsteinFlow c) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hJ : IsCompact J) (hl : l ∈ Ioo 0 b) (hρ : StationTimeCutoff J l ρ)
    (hbd : b < d) (hd : l+d ≤ 2*b)
    {N : ℕ} {K M δ H : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (tests : ∀ θ ∈ closedBall center B.r, ∃ (D : ℝ) (Y : FrameOp) (q : List Factor),
      FlightFrameSlice B θ D Y ∧ q.length ≤ N ∧ (∀ v ∈ q, FlightFrameFactor b K v) ∧
      StationWaveProjectedTests e (B.z θ) (fun t => Q (θ,t)) d l ρ Y q M δ H) :
    ∃ ψ, StationTimeCutoff J l ψ ∧ StationTemporalEstimate B Q l ψ := by
  classical
  obtain ⟨ψ,hψ,larger⟩ := StationTimeCutoff.inside hρ hJ
  obtain ⟨L,hL,σ,hσ,score⟩ :=
    A.projectedScore W₁ hW₁ F.base hLift hRadius hl hψ hbd hd larger N K H hM hδ
  obtain ⟨P,hP,limit⟩ := A.boxLimit W W₁ hW hW₁ F.base hLift hRadius hl hψ
  choose! D Y q slices lengths factors bounds using tests
  refine ⟨ψ,hψ,A.incidentTemporal W W₁ hW hW₁ F hl hψ D Y q slices lengths factors ?_⟩
  refine ⟨P*L,mul_nonneg hP hL,σ,hσ,?_⟩
  intro θ hθ i hi s hs a ha sign z hz supp v Z y
  have hv : v = stationWaveUndo (Y θ) (q θ) := by
    have eq : ((q θ).map (fun d (_ : ℝ) => d)).map (fun f => f 0) = q θ := by
      simp [Function.comp_def]
    unfold v
    rw [eq,← stationWaveEquatorLog (slices θ hθ)]
  let R := 1+s^2+|(i.2:ℝ)|+(i.1.degree:ℝ)
  have hR : 1 ≤ R := le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg s)) (abs_nonneg _))
    (Nat.cast_nonneg _)
  have eq : 1+s^2+((i.1.degree:ℝ)+|(i.2:ℝ)|) = R := by unfold R; ring
  rw [hv,eq,← div_mul_eq_mul_div]
  refine stationWaveMomentUnit (Y θ) (q θ) Z (ball (s^2 • a) 10) (P*L/R^15) ?_ z hz supp
  intro f hf unit support
  exact limit θ hθ i hi hL hR _ _ (score θ hθ (slices θ hθ) (lengths θ hθ)
    (factors θ hθ) (bounds θ hθ) i.1 hi i.2 s hs a ha sign f hf unit support)

/-- A single Cartesian bound suffices before angular projection. -/
theorem StationOpticalPair.sharpTemporal (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (F : EinsteinFlow c) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hJ : IsCompact J) (hl : l ∈ Ioo 0 b) (hρ : StationTimeCutoff J l ρ)
    (hbd : b < d) (hd : l+d ≤ 2*b)
    {N : ℕ} {K M δ H : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (tests : ∀ θ ∈ closedBall center B.r, ∃ (D : ℝ) (Y : FrameOp) (q : List Factor),
      FlightFrameSlice B θ D Y ∧ q.length ≤ N ∧ (∀ v ∈ q, FlightFrameFactor b K v) ∧
      StationWaveSharpTests e (B.z θ) (fun t => Q (θ,t)) d l ρ Y q M δ H) :
    ∃ ψ, StationTimeCutoff J l ψ ∧ StationTemporalEstimate B Q l ψ := by
  obtain ⟨P,hP,project⟩ := stationWaveProjectSharp c
  refine A.projectedTemporal W W₁ hW hW₁ F hLift hRadius hJ hl hρ hbd hd
    (N := N) (K := K) (H := H) (mul_nonneg hP hM) hδ ?_
  intro θ hθ
  obtain ⟨D,Y,q,hY,hN,hq,test⟩ := tests θ hθ
  exact ⟨D,Y,q,hY,hN,hq,project hM test⟩

end QG.Scalar.Measurements.Stations
