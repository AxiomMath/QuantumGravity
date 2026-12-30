import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbolRead
import QG.Scalar.Fields.Flight.Columns.FlightFrameRowAction
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentSeries

/-! The Cartesian generator row acts on the very same Fourier
column as the screened input. All carrier moments of that column
are uniform before the ray, phase and operator are chosen. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 680000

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

open private grazingIntegrated_temperate from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

theorem flight_frame_symbol_operator (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ i, 0 ≤ S i) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {V : In},
    (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∀ {l d : ℝ}, 1 ≤ l → 0 < d → ∀ {order : ℕ → ℕ} {T : ℕ → ℝ}, (∀ i, 0 ≤ T i) →
    ∀ {y p : Space3} {F : Phase → ℂ} {G : Component → Component → Phase → ℂ},
    PilotGrazingSymbolBounds l d n 2 order T F →
    (∀ i j, PilotGrazingSymbolBounds l d n 0 order T (G i j)) →
    ∀ {A : Op} {B : Component → Component → Op},
    FlightFrameLeftAction (fun x k => F (x-y,(l^2)⁻¹ • k-p)) A →
    (∀ i j, FlightFrameLeftAction (fun x k => G i j (x-y,(l^2)⁻¹ • k-p)) (B i j)) →
    ∀ {v w : amplitudeSpace}, FlightFrameSymbol n S l y p F G v w →
    ∃ u : Slots, (∀ i, FlightFrameMoment l p m (u i) C) ∧
      v = V u ∧ w = V (fun i => (l:ℂ)^2 • A (u i) + ∑ j, B i j (u j)) := by
  obtain ⟨C,hC,hMoment⟩ := flight_frame_moment_series S n m
  refine ⟨C,hC,?_⟩
  intro V hV l d hl hd order T hT y p F G hF hG A B hA hB v w hw
  obtain ⟨g,f,D,hg,hf,hD,hv,he⟩ := hw.read hV hS hl hd hT hF hG
  let u : Slots := fun i => (faceFlatComplexFourier (f i)).toLp 2 volume
  refine ⟨u,fun i => hMoment hl y p (fun j => g j i) (f i) (fun j hj => hg j hj i) (hf i),hv,?_⟩
  rw [he]
  congr 1
  funext i
  let R := fun j (z : Phase) => l^2 • (if i = j then F z else 0) + G i j z
  let H := fun j => (if i = j then (l:ℂ)^2 • A else 0) + B i j
  have hR (j) : (R j).HasTemperateGrowth := by
    have hg' := grazingIntegrated_temperate hl hT (G i j) (hG i j)
    by_cases h : i = j
    · simp only [R,ite_eq_left h]
      exact ((Function.HasTemperateGrowth.const (l^2)).smul
        (grazingIntegrated_temperate hl hT F hF)).add hg'
    simpa only [R,ite_eq_right h,smul_zero,zero_add] using hg'
  have hH (j) : FlightFrameLeftAction (fun x k => R j (x-y,(l^2)⁻¹ • k-p)) (H j) := by
    by_cases h : i = j
    · simp only [H,R,ite_eq_left h,Complex.real_smul,Complex.ofReal_pow]
      exact (hA.scale ((l:ℂ)^2)).add (hB i j)
    simpa only [H,R,ite_eq_right h,smul_zero,zero_add] using hB i j
  rw [flight_frame_row_action (l := l) (y := y) (p := p) (R := R) (A := H) (hD i) hR hH]
  simp only [H,add_apply,Finset.sum_add_distrib,u]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl,smul_apply]
  · intro j _ hj
    rw [ite_eq_right hj.symm,zero_apply]
  · simp

end QG.Scalar.Fields
