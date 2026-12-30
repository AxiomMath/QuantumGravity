import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowSeries
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameSymbols

/-! Point and ray estimates for the same windowed lower matrix. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 3000000

local notation "Time" => Param × ℝ
local notation "Phase" => Space3 × Space3

variable {n : ℕ}

def pilotGrazingLower (l : ℝ)
    (A : Component → Component → Fin (n+1) → Time → Space3 → Space3 → ℂ)
    (θ : Param) (t : ℝ) (y p : Space3) (i j : Component) : Phase → ℂ :=
  flightFrameWindowSeries l (fun r => A i j r (θ,t)) (y,p)

theorem pilotGrazingLower_bounds {I K : Set (Time)} (hI : IsOpen I)
    (hK : IsCompact K) (hKI : K ⊆ I)
    (A : Component → Component → Fin (n+1) → Time → Space3 → Space3 → ℂ)
    (B : Component → Component → Fin (n+1) → Space3 → ℂ)
    (h : ∀ i j r, FlightFrameSeparable I (A i j r) (B i j r)) :
    ∃ T : ℕ → ℝ, (∀ j, 0 ≤ T j) ∧ ∀ᶠ l : ℝ in atTop,
      (∀ θ t, (θ,t) ∈ K → ∀ y p : Space3, ∀ i j, ∀ d k, ∀ U : ℕ → ℝ, (∀ r, 0 ≤ U r) →
        PilotGrazingSymbolBounds l d k 0 0 (U+T) (pilotGrazingLower l A θ t y p i j)) ∧
      ∀ θ : Param, ∀ Δ : ℝ, ∀ y p : ℝ → Space3, ∀ g : Metric4,
        let J := Icc (-Δ) Δ
        let G := fun t => pilotGrazingLower l A θ t (y t) (p t)
        (∀ t ∈ J, (θ,t) ∈ K) → ScalarModel.Stations.ray g (-Δ) Δ y p →
        (∀ t ∈ J, ∀ j, j ≠ sc → A sc j 0 (θ,t) (y t) (p t) = 0) →
        (∀ i j k, ContinuousOn (fun t => iteratedFDeriv ℝ k (G t i j) 0) J) ∧
        (∀ t ∈ J, ∀ i j, ∀ d k, PilotGrazingSymbolBounds l d k 0 0 T (G t i j)) ∧
        ∀ t ∈ J, ∀ j, j ≠ sc → PilotGrazingCentralEntry true l (G t sc j 0) := by
  obtain ⟨T, hT, hSeries⟩ := flight_frame_window_series
    (F := fun ij : Component × Component => A ij.1 ij.2)
    (G := fun ij => B ij.1 ij.2) (fun ij => h ij.1 ij.2) hI hK hKI
  refine ⟨T, hT, ?_⟩
  filter_upwards [hSeries] with l hl
  refine ⟨?_, ?_⟩
  · intro θ t hθ y p i j d k U hU
    obtain ⟨hSmooth, hNear, hFar⟩ := (hl.2 _ hθ (y, p) (i, j)).1 d k
    have hAdd (r : ℕ) : T r ≤ (U + T) r := le_add_of_nonneg_left (hU r)
    refine ⟨hSmooth, fun r z hz => (hNear r z hz).trans (hAdd r), ?_⟩
    intro r z hz
    refine (hFar r z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (hAdd r) (by simp)
  · intro θ Δ y p g J G hθ hRay hZero
    have hy : ContinuousOn y J := fun t ht => (hRay t ht).2.1.continuousAt.continuousWithinAt
    have hp : ContinuousOn p J := fun t ht => (hRay t ht).2.2.continuousAt.continuousWithinAt
    have hPath : ContinuousOn (fun t => ((θ, t), (y t, p t))) J :=
      (continuousOn_const.prodMk continuousOn_id).prodMk (hy.prodMk hp)
    refine ⟨?_, ?_, ?_⟩
    · intro i j k
      have hContinuous := (hl.1 (i, j) k).comp hPath (fun t ht => ⟨hθ t ht, mem_univ _⟩)
      exact hContinuous
    · intro t ht i j
      exact (hl.2 _ (hθ t ht) (y t, p t) (i, j)).1
    · intro t ht j hj
      obtain ⟨hBound, hSmall⟩ := (hl.2 _ (hθ t ht) (y t, p t) (sc, j)).2 (hZero t ht j hj)
      exact hBound.trans hSmall


end QG.Scalar.Measurements.Stations
