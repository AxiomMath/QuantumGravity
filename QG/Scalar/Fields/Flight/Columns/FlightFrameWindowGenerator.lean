import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbolOperator
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowSeriesAction
import QG.Scalar.Fields.Flight.Screen.FlightFrameGermVelocity

/-! Uniform reduction of the actual moving and frozen generator
tests to the windowed operator on a single column. Both tests can
use the very same order of the carrier moment. -/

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

open Canonical.BH.RegularFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {F : E → Symbol} {a : Space3 → ℂ} {N : ℕ}
    {G : Component → Component → Fin (N+1) → E → Symbol}

def flightFrameGeneratorOp (l : ℝ) (H : Symbol)
    (D : Component → Component → Fin (N+1) → Symbol) (u : Slots) : Slots :=
  fun i => (l:ℂ)^2 • flightFrameWindowOp H l (u i) +
    ∑ j, flightFrameWindowSeriesOp l (D i j) (u j)

theorem flight_frame_window_generator (c : Constants)
    {R : ℝ} (hR : 1 ≤ R) (n : ℕ) {d : ℝ} (hd : 0 < d)
    (T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i)
    (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ L ≥ (1:ℝ), ∀ {V : In},
    (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∀ {l : ℝ}, 1 ≤ l → IsOpen I → ∀ {t : E}, t ∈ I →
    FlightFrameSeparable I F a →
    (∀ i j r, FlightFrameSeparable I (G i j r) 0) →
    ∀ (y p : Space3) (A : Phase → ℂ),
    let D := flightFrameWindowAt (F t) (y,p)
    let H := fun i j => flightFrameWindowSeries l (fun r => G i j r t) (y,p)
    PilotGrazingSymbolBounds l d n 2 0 T A →
    PilotGrazingSymbolBounds l d n 2 0 T D →
    (∀ i j, PilotGrazingSymbolBounds l d n 0 0 T (H i j)) →
    A =ᶠ[nhds 0] D → ∀ {v w : amplitudeSpace}, FlightFrameSymbol n S l y p A H v w →
    ∃ u : Slots, (∀ i, FlightFrameMoment l p m (u i) L) ∧ v = V u ∧
      let w' := V (flightFrameGeneratorOp l (F t) (fun i j r => G i j r t) u)
      FlightFrameSymbol n S l y p D H v w' ∧
      ∀ {P B : FrameOp}, ‖P‖ ≤ R → ∀ {η : ℂ}, ‖η‖ = 1 → ∀ {z : Amp}, Amplitude z →
      ∀ {r : ℕ}, r < n → ∀ {M : ℝ},
      normAmp (flightFrameVelocity c l P B η v w' - z) ≤ M*(l⁻¹)^r →
      normAmp (flightFrameVelocity c l P B η v w - z) ≤ (C+M)*(l⁻¹)^r := by
  obtain ⟨C,hC,hReplace⟩ := flight_frame_germ_velocity c hR S hS n hd 0 T hT
  obtain ⟨L,hL,hRead⟩ := flight_frame_symbol_operator n S hS m
  refine ⟨C,hC,L,hL,?_⟩
  intro V hV l hl hI t ht hF hG y p A D H hA hD hH he v w hw
  obtain ⟨w',hs,hPrice⟩ := hReplace hl hA hD hH he hw
  obtain ⟨u,hu,hv,hw'⟩ := hRead hV hl hd hT hD hH
    (hF.window_at hI ht l y p)
    (fun i j => flight_frame_window_series_action (hG i j) hI ht l y p) hs
  refine ⟨u,hu,hv,?_⟩
  intro z
  have hz : w' = z := hw'
  rw [← hz]
  exact ⟨hs,hPrice⟩

end QG.Scalar.Fields
