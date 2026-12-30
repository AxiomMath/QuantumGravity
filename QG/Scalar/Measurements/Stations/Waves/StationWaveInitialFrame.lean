import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrderedAt
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp
import QG.Scalar.Measurements.Stations.Waves.StationWaveLogSlice

/-! One bound for the initial frame on the whole closed parameter ball. -/

noncomputable section

open Set Metric

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Fields
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open scoped BigOperators

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp
local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ

theorem stationWaveInitialFrame {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ}
    {center : Param} (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {I : Set (Time)} (hI : IsOpen I)
    (ht : ∀ θ ∈ closedBall center B.r, (θ,0) ∈ I)
    {p : Time → Function3} (hp : FlightFrameCoefficient I p)
    (he : ∀ θ ∈ closedBall center B.r, ∀ z : Space3, z ≠ 0 →
      p (θ,0) z = Real.log ((B.A θ).ψ (0,‖z‖)^4))
    {n : ℕ} {F : Fin n → Time → Space3 → Space3 → Mat}
    {g : Fin n → Param → ℝ → Factor}
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (F i) (g i)) :
    ∃ D ≥ (0:ℝ), ∃ K ≥ (1:ℝ), ∀ θ ∈ closedBall center B.r,
      FlightFrameSlice B θ D (pilotGrazingLogOp (p (θ,0))) ∧
      let q := (pilotGrazingCorrections g θ).map (fun f => f 0)
      q.length ≤ n ∧ ∀ d ∈ q, FlightFrameFactor b K d := by
  classical
  let S : Set (Time) := closedBall center B.r ×ˢ ({0} : Set ℝ)
  have hS : IsCompact S := (isCompact_closedBall center B.r).prod isCompact_singleton
  have hSI : S ⊆ I := by
    rintro ⟨θ, t⟩ ⟨hθ, ht₀⟩
    have hZero : t = (0:ℝ) := mem_singleton_iff.mp ht₀
    subst t
    exact ht θ hθ
  choose C hC hShift using fun i =>
    pilotGrazingQuantizedShift hI hS hSI B.spans.1.le (Nat.succ_pos _) (hg i)
  let K : ℝ := max 1 (∑ i, C i)
  have hCK (i : Fin n) : C i ≤ K :=
    (Finset.single_le_sum (fun j _ => zero_le_one.trans (hC j))
      (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨_, _, D, hD, hFrame⟩ := flight_frame_leading B hτ E hLift hRadius
  refine ⟨D, hD, K, le_max_left _ _, ?_⟩
  intro θ hθ
  obtain ⟨A, _, hSlice, _⟩ := hFrame θ hθ
  refine ⟨?_, ?_⟩
  · rw [← stationWaveLogSlice hSlice hI hp (ht θ hθ) (he θ hθ)]
    exact hSlice
  · dsimp only [pilotGrazingCorrections]
    rw [List.map_map]
    refine ⟨by simp, ?_⟩
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact ((hShift i θ 0 ⟨hθ, mem_singleton 0⟩).1.mono (hCK i)).1

end QG.Scalar.Measurements.Stations
