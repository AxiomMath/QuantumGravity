import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowBounds
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMovingCoefficients

/-! Continuity and uniform bounds of the translated generator along a moving ray. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open Filter Set MeasureTheory
open scoped Matrix SchwartzMap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Phase" => Space3 × Space3
local notation "Mat" => Matrix Axis Axis ℂ
local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I K : Set E} {F : E → Symbol} {a : Space3 → ℂ} {N : ℕ}
    {G : Component → Component → Fin (N+1) → E → Symbol}

theorem flight_frame_time_window_jets (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hF : FlightFrameSeparable I F a) (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0) :
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {J : Set ℝ} {u : ℝ → E} {y p : ℝ → Space3} {B : ℝ → Mat},
      ContinuousOn u J → MapsTo u J K → ContinuousOn y J → ContinuousOn p J →
      (∀ i j, ContinuousOn (fun t => B t i j) J) →
      let D := fun t => flightFrameWindowAt (F (u t)) (y t,p t)
      let H := fun t i j => flightFrameWindowSeries l (fun r => G i j r (u t)) (y t,p t)
      (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (H t) (B t) a d) J) ∧
      (∀ k i : ℕ, ∀ h : PilotGrazingPair k, ∀ a d,
        ContinuousOn (fun t => pilotGrazingCoefficients (D t) (H t) i h a d) J) ∧
      ∀ t ∈ J, ∀ d : ℝ, ∀ n : ℕ, PilotGrazingSymbolBounds l d n 2 0 T (D t) ∧
        ∀ i j, PilotGrazingSymbolBounds l d n 0 0 T (H t i j) := by
  obtain ⟨hWindow, hCompact, hZero, _⟩ := flight_frame_window
  have hLeading := (hF.translated hI hK hKI hWindow hCompact hZero).1
  obtain ⟨T, hT, hBounds⟩ := flight_frame_window_bounds hI hK hKI hF hG
  refine ⟨T, hT, ?_⟩
  filter_upwards [hBounds] with l hl
  intro J u y p B hu huK hy hp hB D H
  let z (t : ℝ) : E × Phase := (u t,y t,p t)
  have hz : ContinuousOn z J := hu.prodMk (hy.prodMk hp)
  have hzK : MapsTo z J (K ×ˢ univ) := fun t ht => ⟨huK ht, mem_univ _⟩
  have hzI : MapsTo z J (I ×ˢ univ) := fun t ht => ⟨hKI (huK ht), mem_univ _⟩
  have hD (n : ℕ) : ContinuousOn (fun t => iteratedFDeriv ℝ n (D t) 0) J := by
    have hTranslate (t : ℝ) : D t = fun w : Phase =>
        flightFrameWindow (p t + w.2) * F (u t) (y t + w.1) (p t + w.2) := rfl
    have h := (hLeading n).comp hz hzI
    simpa only [Function.comp_def, z, hTranslate] using h
  have hH (i j : Component) (n : ℕ) :
      ContinuousOn (fun t => iteratedFDeriv ℝ n (H t i j) 0) J := by
    have h := (hl.1 i j n).comp hz hzK
    simpa only [Function.comp_def, z, H] using h
  obtain ⟨hConstant, hCoefficients⟩ :=
    pilotGrazingMovingCoefficients (F := D) (G := H) (B := B) hB hD hH
  refine ⟨hConstant, hCoefficients, fun t ht d n => ?_⟩
  obtain ⟨hDBound, hHBound⟩ := hl.2 (u t) (huK ht) (y t,p t) d n
  exact ⟨hDBound, fun i j => (hHBound i j).1⟩

end QG.Scalar.Fields
