import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogRows
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogPair
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExpansion

/-! Each physical quadrature has the full expansion of the
compressed logarithm, with its actual tangent on the lower row. -/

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

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)

local notation "Symbol" => Space3 → Space3 → ℂ

theorem flight_frame_log_quadrature {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Set E} (hI : IsOpen I) {p q : E → Function3}
    (hp : FlightFrameCoefficient I p) (hq : FlightFrameCoefficient I q) (s : ℝ) (a b : Ix) :
    let f := fun i => (s * flightFrameScale i) • p
    let g := fun i => (s * flightFrameScale i) • q
    ∃ H : ℕ → E → Symbol,
      FlightFrameExpansion I 0 (fun t _ => flightFrameBlock
        (NormedSpace.exp ((s:ℂ) • flightFrameLogBlocks (p t) (q t))) a b)
        H (fun _ => if a = b then 1 else 0) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 →
        H 0 t x k = flightFrameTangentEnd f g t x (fun i => if i = b then 1 else 0) a := by
  intro f g
  let D := fun t => flightFrameTangentBlocks (flightFrameLogEntry (p t)) (flightFrameLogEntry (q t))
  let A := fun i j t => (s:ℂ) • D t i j
  obtain ⟨B,hB,hAct⟩ := flight_frame_log_rows hI hp hq s
  obtain ⟨H,hH,he⟩ := flight_frame_tangent_expansion (A := A) (p := f) (q := g) (B := B)
    hI (fun i => hp.scale _) (fun i => hq.scale _) hB hAct a b
  refine ⟨H,hH.congr ?_ (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl),he⟩
  intro t ht l hl
  have h : (s:ℂ) • flightFrameLogBlocks (p t) (q t) = flightFrameBlocks (fun i j => A i j t) := by
    apply ContinuousLinearMap.ext
    intro u
    funext i
    simp only [smul_apply,Pi.smul_apply,flightFrameLogBlocks,flight_frame_blocks_apply,A,D,Finset.smul_sum]
  rw [h]

end QG.Scalar.Fields
