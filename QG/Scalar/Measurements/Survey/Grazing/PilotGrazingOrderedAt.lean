import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedCovariance
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedShift
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingOrdered
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedStrip

/-! Shift, rotation covariance, and local rows for the supplied ordered factors. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Laboratory
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Binding.PressureFillingGateCovariance
open scoped BigOperators Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp
local notation "Time" => Param × ℝ
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ

theorem pilotGrazingOrderedAt {b τ ρ : ℝ} {center : Param} {u : ℝ}
    (hb : 0 ≤ b) (hτ : 0 < τ) {I : Set (Time)} (hI : IsOpen I)
    (hKI : cthickening ρ (closedBall center u) ×ˢ Icc (-(τ/2)) (τ/2) ⊆ I)
    {n : ℕ} {F : Fin n → Time → Space3 → Space3 → Mat}
    {g : Fin n → Param → ℝ → Factor}
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (F i) (g i))
    (hRot : ∀ θ ∈ closedBall center u, ∀ i (O : Rot) x, ∀ k ∈ sphere (0:Space3) 1,
      ∀ w : Fibre, (F i (θ,0) (O x) (O k)).mulVec ((componentRotation O).mulVec w) =
        (componentRotation O).mulVec ((F i (θ,0) x k).mulVec w)) :
    ∃ W ≥ (1:ℝ),
      let a := pilotGrazingCorrections g
      (∀ β ∈ cthickening ρ (closedBall center u), (a β).length ≤ n ∧
        ∀ t, |t| < τ/2 → ∀ h ∈ a β, FlightFrameShift b W (h t) ∧
          DifferentiableAt ℝ (fun v => (h v).1) t ∧ DifferentiableAt ℝ (fun v => (h v).2) t ∧
          ‖deriv (fun v => (h v).1) t‖ ≤ W ∧ ‖deriv (fun v => (h v).2) t‖ ≤ W) ∧
      (∀ θ ∈ closedBall center u, ∀ q ∈ (a θ).map (fun f => f 0),
        ∀ (O : Rot) (v w : amplitudeSpace),
          frameRep w.val =ᵐ[volume] facePastRotateAmp O (frameRep v.val) →
          frameRep (q.1 w).val =ᵐ[volume] facePastRotateAmp O (frameRep (q.1 v).val)) ∧
      ∀ N : ℕ, ∀ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) →
        ∃ T : ℕ → ℝ, (∀ i, 0 ≤ T i) ∧ ∃ M ≥ (1:ℝ), ∀ E ≥ M, ∀ {l : ℝ}, 2 ≤ l →
        ∀ θ ∈ closedBall center u, ∀ t, |t| < τ/2 →
        ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
          PilotGrazingLocalRows N S l 1 E 0 0 T y p ((a θ).map fun f => f t) := by
  classical
  let K := cthickening ρ (closedBall center u) ×ˢ Icc (-(τ/2)) (τ/2)
  have hK : IsCompact K := (isCompact_closedBall center u).cthickening.prod isCompact_Icc
  have inside (θ : Param) (hθ : θ ∈ closedBall center u) (t : ℝ) (ht : |t| < τ/2) :
      (θ,t) ∈ K := ⟨self_subset_cthickening _ hθ, abs_le.mp ht.le⟩
  choose C hC bounds using fun i => pilotGrazingQuantizedShift hI hK hKI hb
    (Nat.succ_pos _) (hg i)
  let W : ℝ := max 1 (∑ i, C i)
  have hCW (i : Fin n) : C i ≤ W :=
    (Finset.single_le_sum (fun j _ => zero_le_one.trans (hC j))
      (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨W, le_max_left _ _, ?_⟩
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    refine ⟨by simp [a, pilotGrazingCorrections], ?_⟩
    intro t ht h hh
    change h ∈ (List.finRange n).reverse.map (fun i => g i β) at hh
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh
    obtain ⟨hShift, hLeft, hRight, hDLeft, hDRight⟩ := bounds i β t ⟨hβ, abs_le.mp ht.le⟩
    exact ⟨hShift.mono (hCW i), hLeft, hRight, hDLeft.trans (hCW i), hDRight.trans (hCW i)⟩
  · intro θ hθ q hq O
    dsimp only [a, pilotGrazingCorrections] at hq
    rw [List.map_map] at hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    have hθ0 : (θ, (0 : ℝ)) ∈ I :=
      hKI (inside θ hθ 0 (by rw [abs_zero]; exact half_pos hτ))
    exact pilotGrazingQuantizedCovariance hI (Nat.succ_pos _) (hg i) hθ0 O (hRot θ hθ i O)
  · intro N S hS
    obtain ⟨T, hT, M, hM, rows⟩ := flight_frame_local_rows hI hK hKI (List.finRange n).reverse
      (m := fun i => i.val+1) (F := F) (g := g) (fun i _ => ⟨Nat.succ_pos _, (hg i).restrict hKI⟩) N S hS
    refine ⟨T, hT, M, hM, ?_⟩
    intro E hE l hl θ hθ t ht y p hp hp'
    dsimp only [a, pilotGrazingCorrections]
    rw [List.map_map]
    exact (rows θ t (inside θ hθ t ht) hl y p hp hp').mono hE

end QG.Scalar.Measurements.Stations
