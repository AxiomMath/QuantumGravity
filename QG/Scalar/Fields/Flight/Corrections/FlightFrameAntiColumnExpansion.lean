import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiTangent
import QG.Scalar.Fields.Flight.Corrections.FlightFrameAntiBlocks
import QG.Scalar.Fields.Flight.Corrections.FlightFrameDoubleExpansion
import QG.Scalar.Fields.Flight.Corrections.FlightFrameDecayExponential

/-! The reflected column of a correction has the negative
principal matrix of the tangent. The direct column differs from
the identity by a strictly lower order term. -/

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
local notation "Entries" => Component → Component → Op
local notation "Mat" => Matrix Component Component ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Set E}

theorem flight_frame_anti_column {A B : E → Entries}
    {U V : Component → Component → ℕ → E → Symbol} {m : ℕ}
    (hI : IsOpen I) (hm : 1 ≤ m)
    (hA : ∀ i j, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • A t i j) (U i j) 0)
    (hB : ∀ i j, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • B t i j) (V i j) 0)
    (s : Bool) (i j : Ix) :
    let D := if (false,i) = (s,j) then ContinuousLinearMap.id ℂ FourierLp else 0
    ∃ H : ℕ → E → Symbol, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • (flightFrameBlock (flightFrameAntiColumn (A t) (B t) s) i j - D))
      H 0 ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k =
        if s then (if i.1 = j.1 then -U i.2 j.2 0 t x k else
          if i.1 then -V i.2 j.2 0 t x k else 0) else 0 := by
  intro D
  let T (i j : Ix) (t : E) := flightFrameTangentBlocks (-(A t)) (-(B t)) i j
  let L (i j : Bool × (Ix)) (t : E) := flightFrameDouble (fun a b => T a b t) i j
  obtain ⟨X,hX,h₀⟩ := flight_frame_anti_blocks
    (A := fun i j t => A t i j) (B := fun i j t => B t i j) hI hA hB
  obtain ⟨Y,hY,h₁⟩ := flight_frame_double_expansion (A := T) hI hX
  obtain ⟨H,hH,h₂⟩ := flight_frame_decay_exponential (A := L) hI hm hY (false,i) (s,j)
  refine ⟨H,hH.congr ?_ (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl),?_⟩
  · intro t ht l hl
    rw [flightFrameAntiColumn,flight_frame_block_beta]
  intro t ht x k hk
  rw [h₂ t ht x k hk]
  cases s
  · exact (h₁ i j t ht x k hk).1
  · exact (h₁ i j t ht x k hk).2.trans (h₀ i j t ht x k hk)

end QG.Scalar.Fields
