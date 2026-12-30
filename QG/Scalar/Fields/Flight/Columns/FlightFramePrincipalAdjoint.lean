import QG.Scalar.Fields.Flight.Columns.FlightFramePrincipalCarrier
import QG.Scalar.Fields.Flight.Columns.FlightFrameOpAdjoint
import QG.Scalar.Fields.Flight.Columns.FlightFrameCarrier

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
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

open scoped Topology SchwartzMap

theorem FlightFrameExpansion.adjoint (h : FlightFrameExpansion I d A U a)
    (g : FlightFrameExpansion I e B V b) (hI : IsOpen I)
    {t : E} (ht : t ∈ I)
    (hAB : ∀ l : ℝ, 2 ≤ l → ∀ u v : FourierLp,
      ⟪A t l u,v⟫_ℂ = ⟪u,B t l v⟫_ℂ)
    (p : Space3) (hp : ‖p‖ = 1) :
    ∀ x, conj (U 0 t x p) = V 0 t x p := by
  obtain ⟨T, hT, hP⟩ := flight_frame_carrier
  obtain ⟨hf, hfBound, hfLimit⟩ := h.carrier hI ht T hT hP p hp
  obtain ⟨hg, hgBound, hgLimit⟩ := g.carrier hI ht T hT hP p hp
  apply flight_frame_position_dual hf hg hfBound hgBound
  intro u v
  let u₀ := u.toLp 2 volume
  let v₀ := v.toLp 2 volume
  let P := flightFramePositionOp (fun x => U 0 t x p)
  let Q := flightFramePositionOp (fun x => V 0 t x p)
  let S (l : ℝ) := T (l ^ 2 • p)
  let eA (l : ℝ) := A t l (S l u₀) - S l (P u₀)
  let eB (l : ℝ) := B t l (S l v₀) - S l (Q v₀)
  have hBound : Tendsto (fun l => ‖eA l‖ * ‖v₀‖ + ‖u₀‖ * ‖eB l‖) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hfLimit u).mul_const ‖v₀‖).add ((hgLimit v).const_mul ‖u₀‖)
  have hvanish : ‖⟪P u₀, v₀⟫_ℂ - ⟪u₀, Q v₀⟫_ℂ‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hBound ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with l hl
    have hInner : ⟪eA l, S l v₀⟫_ℂ - ⟪S l u₀, eB l⟫_ℂ =
        ⟪u₀, Q v₀⟫_ℂ - ⟪P u₀, v₀⟫_ℂ := by
      dsimp only [eA, eB]
      rw [inner_sub_left, inner_sub_right, hAB l hl, (S l).inner_map_map, (S l).inner_map_map]
      abel
    rw [norm_sub_rev, ← hInner]
    have hLeft := norm_inner_le_norm (𝕜 := ℂ) (eA l) (S l v₀)
    have hRight := norm_inner_le_norm (𝕜 := ℂ) (S l u₀) (eB l)
    rw [(S l).norm_map] at hLeft hRight
    exact (norm_sub_le _ _).trans (add_le_add hLeft hRight)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hvanish)

end QG.Scalar.Fields
