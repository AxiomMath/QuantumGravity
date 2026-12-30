import QG.Scalar.Fields.Flight.Corrections.FlightFrameMarch
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogAction

/-! Exact realization of the two projected rows on arbitrary
input slots. Logarithm kernels determine unique operators. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul


local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)
local notation "Pair" => amplitudeSpace × amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3

attribute [local instance] flightFrameTopology frameTangentTopology

def FlightFrameChange (U : Out) (V : In) (T : PairOp) (P Z : Split) : Prop :=
  FlightFrameTransport U T P Z ∧
    ∀ u : Slots, run P u = U (T (V u,0)).1 ∧ run Z u = U (T (V u,0)).2

variable {U : Out} {V : In} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {p q : E → Function3}

theorem flight_frame_log_unique (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    {t : E} (ht : t ∈ I) {A B : FrameOp} (hA : FlightFrameLogKernel (p t) A)
    (hB : FlightFrameLogKernel (p t) B) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  rw [flight_frame_log_action hU hV flight_frame_J.1.1 hI hp ht hA,
    flight_frame_log_action hU hV flight_frame_J.1.1 hI hp ht hB]

theorem flight_frame_log_change
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) (hI : IsOpen I)
    (hp : FlightFrameCoefficient I p) (hq : FlightFrameCoefficient I q)
    {t : E} (ht : t ∈ I) {A B : FrameOp} (hA : FlightFrameLogKernel (p t) A)
    (hB : FlightFrameLogKernel (q t) B) :
    let L := flightFrameLogColumn (p t) (q t)
    FlightFrameChange U V (NormedSpace.exp (flightFrameTangentOp (-A) (-B)))
      (flightFrameRow L false) (flightFrameRow L true) := by
  intro L
  exact ⟨flight_frame_log_transport hU hV hVU hI hp hq ht hA hB,
    flight_frame_row hU hV hVU (flight_frame_log_columns hU hV hVU hI hp hq ht hA hB)⟩

end QG.Scalar.Fields
