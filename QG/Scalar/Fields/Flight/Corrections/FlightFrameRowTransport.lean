import QG.Scalar.Fields.Flight.Corrections.FlightFrameRow
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTransport
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSymmetry
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogColumn
import QG.Scalar.Fields.Flight.Corrections.FlightFrameQuantizedSymmetry

/-! The two actual frame changes on the open chart transport
both the cotangent generator and its normalized error. -/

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

local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul

variable {U : Out} {V : In} {P Z R : Split} {A B : FrameOp}

theorem flight_frame_row_transport
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hA : ∀ u v, (⟪u,A v⟫_ℂ).im = (⟪v,A u⟫_ℂ).im)
    (hB : ∀ u v, (⟪u,B v⟫_ℂ).im = (⟪v,B u⟫_ℂ).im)
    (hi : ∀ u, A (Complex.I • u) = -Complex.I • A u)
    {L : Bool → JointOp}
    (hT : ∀ u : Doubled, NormedSpace.exp (flightFrameTangentOp (-A) (-B)) (flightFrameProjectPair V u) =
      flightFrameProjectPair V (L false u + L true (fun i => flightFrameJ (u i)))) :
    FlightFrameTransport U (NormedSpace.exp (flightFrameTangentOp (-A) (-B)))
      (flightFrameRow L false) (flightFrameRow L true) := by
  have hMask (a s : Bool) : S * flightFrameRow L a s * S = flightFrameRow L a s := by
    unfold flightFrameRow
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,flight_frame_screen_op_exact.2.2,
      Matrix.mul_assoc _ S S,flight_frame_screen_op_exact.2.2]
  exact flight_frame_transport hU hV hVU hA hB hi (hMask _) (hMask _)
    (flight_frame_row hU hV hVU hT)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flight_frame_log_transport
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) {I : Set E} (hI : IsOpen I)
    {p q : E → Function3} (hp : FlightFrameCoefficient I p) (hq : FlightFrameCoefficient I q)
    {t : E} (ht : t ∈ I) (hA : FlightFrameLogKernel (p t) A)
    (hB : FlightFrameLogKernel (q t) B) :
    let L := flightFrameLogColumn (p t) (q t)
    FlightFrameTransport U (NormedSpace.exp (flightFrameTangentOp (-A) (-B)))
      (flightFrameRow L false) (flightFrameRow L true) := by
  obtain ⟨ha,hi⟩ := (flight_frame_log_symmetry hI hp ht).2 A hA
  exact flight_frame_row_transport hU hV hVU ha
    ((flight_frame_log_symmetry hI hq ht).2 B hB).1 hi
    (flight_frame_log_columns hU hV hVU hI hp hq ht hA hB)

local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => E × ℝ

def flightFrameAdjustTangent (g : ℝ → Factor) (t : ℝ) : PairOp :=
  let d := (deriv (fun s => (g s).1) t,deriv (fun s => (g s).2) t)
  NormedSpace.exp (flightFrameTangentOp (-flightFramePart (g t)) (-flightFramePart d))

theorem FlightFrameQuantizedMatrix.transport
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) {I : Set (Time)} (hI : IsOpen I)
    {n : ℕ} {F : Time → Space3 → Space3 → Mat} {g : E → ℝ → Factor}
    (hg : FlightFrameQuantizedMatrix I I n F g) (hn : 1 ≤ n) {θ : E} {t : ℝ}
    (ht : (θ,t) ∈ I) {L : Bool → JointOp}
    (hT : ∀ u : Doubled, flightFrameAdjustTangent (g θ) t (flightFrameProjectPair V u) =
      flightFrameProjectPair V (L false u + L true (fun i => flightFrameJ (u i)))) :
    FlightFrameTransport U (flightFrameAdjustTangent (g θ) t)
      (flightFrameRow L false) (flightFrameRow L true) := by
  let d := (deriv (fun s => (g θ s).1) t,deriv (fun s => (g θ s).2) t)
  have h := hg.symmetry hI hn ht
  obtain ⟨ha,hi⟩ := h (g θ t) (Set.mem_insert _ _)
  exact flight_frame_row_transport hU hV hVU ha (h d (by simp [d])).1 hi hT

end QG.Scalar.Fields
