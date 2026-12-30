import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowGenerator

/-! A common derivative budget for the moving Hamiltonian,
the lower entries and both frozen extensions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)


open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Phase" => Space3 × Space3
local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F : E → Symbol} {a : Space3 → ℂ} {N : ℕ}
  {G : Component → Component → Fin (N+1) → E → Symbol}

theorem flight_frame_window_bounds (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hF : FlightFrameSeparable I F a) (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0) :
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ ∀ᶠ l : ℝ in atTop,
    let H := fun t z i j => flightFrameWindowSeries l (fun r => G i j r t) z
    (∀ i j n, ContinuousOn (fun q : E × Phase => iteratedFDeriv ℝ n (H q.1 q.2 i j) 0)
      (K ×ˢ univ)) ∧
    ∀ t ∈ K, ∀ z : Phase, ∀ d : ℝ, ∀ n : ℕ,
      PilotGrazingSymbolBounds l d n 2 0 T (flightFrameWindowAt (F t) z) ∧
      ∀ i j, PilotGrazingSymbolBounds l d n 0 0 T (H t z i j) ∧
        (G i j 0 t z.1 z.2 = 0 → ‖H t z i j 0‖ ≤ l⁻¹) := by
  obtain ⟨hW,hC,h₀,_⟩ := flight_frame_window
  obtain ⟨U,hU,hBound⟩ := (hF.translated hI hK hKI hW hC h₀).2
  obtain ⟨V,hV,hSeries⟩ := flight_frame_window_series
    (F := fun ij : Component × Component => G ij.1 ij.2)
    (fun ij => hG ij.1 ij.2) hI hK hKI
  have hu : U ≤ U+V := fun n => le_add_of_nonneg_right (hV n)
  have hv : V ≤ U+V := fun n => le_add_of_nonneg_left (hU n)
  refine ⟨U+V,fun n => (hU n).trans (hu n),?_⟩
  filter_upwards [hSeries,eventually_ge_atTop (1:ℝ)] with l h hl
  intro H
  refine ⟨fun i j => h.1 (i,j),?_⟩
  intro t ht z d n
  refine ⟨flight_frame_symbol_enlarge hl (by omega) hU hu (hBound t ht z l d n),?_⟩
  intro i j
  obtain ⟨bounds,central⟩ := h.2 t ht z (i,j)
  exact ⟨flight_frame_symbol_enlarge hl le_rfl hV hv (bounds d n),
    fun h₀ => (central h₀).1.trans (central h₀).2⟩

end QG.Scalar.Fields
