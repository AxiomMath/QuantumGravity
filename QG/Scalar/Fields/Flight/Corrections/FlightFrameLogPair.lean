import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogExtend
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpSplit
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentBlocks
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentInverse

/-! Physical projection of the logarithmic pair. The two complex
flows act on opposite real quadratures of the same data. -/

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

def flightFrameProjectPair (V : In) : (Doubled) →L[ℂ] amplitudeSpace × amplitudeSpace :=
  let R := fun s : Bool => V ∘L ContinuousLinearMap.pi
    (fun i : Component => ContinuousLinearMap.proj (s,i))
  (R false).prod (R true)

theorem flight_frame_project_pair (V : In) (u : Doubled) :
    flightFrameProjectPair V u = (V (fun i => u (false,i)), V (fun i => u (true,i))) := rfl

def flightFrameLogBlocks (p q : Function3) : JointOp :=
  flightFrameBlocks (flightFrameTangentBlocks (flightFrameLogEntry p) (flightFrameLogEntry q))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {p q : E → Function3}

private theorem log_blocks_reflect (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (hq : FlightFrameCoefficient I q) {t : E} (ht : t ∈ I) (u : Doubled) :
    (fun i => flightFrameJ (flightFrameLogBlocks (p t) (q t) u i)) =
      flightFrameLogBlocks (p t) (q t) (fun i => flightFrameJ (u i)) := by
  funext i
  rw [flightFrameLogBlocks,flight_frame_blocks_apply,flight_frame_blocks_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold flightFrameTangentBlocks
  split_ifs
  · exact flight_frame_log_flip hI hp ht _ _ _
  · exact flight_frame_log_flip hI hq ht _ _ _
  · simp

theorem flight_frame_log_pair {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (hq : FlightFrameCoefficient I q) {t : E} (ht : t ∈ I) {Y Z : FrameOp}
    (hY : FlightFrameLogKernel (p t) Y) (hZ : FlightFrameLogKernel (q t) Z) (u : Doubled) :
    let A := flightFrameLogBlocks (p t) (q t)
    let v := fun i => flightFrameJ (u i)
    NormedSpace.exp (flightFrameTangentOp (-Y) (-Z)) (flightFrameProjectPair V u) =
      flightFrameProjectPair V ((2:ℂ)⁻¹ •
        (NormedSpace.exp (-A) (u+v) + NormedSpace.exp A (u-v))) := by
  intro A v
  let R := (flightFrameProjectPair V).restrictScalars ℝ
  let T := flightFrameTangentOp Y Z
  let J : (Doubled) →L[ℝ] (Doubled) :=
    ContinuousLinearMap.pi fun i => flightFrameJ ∘L ContinuousLinearMap.proj i
  have hJ (w) : J (J w) = w := funext fun i => flight_frame_J.1.2.2.1 (w i)
  have hA (w) : J (A w) = A (J w) := log_blocks_reflect hI hp hq ht w
  have hT (w : Doubled) : T (R w) = R (A (J w)) := by
    let a := fun i => w (false,i)
    let b := fun i => w (true,i)
    have h := flight_frame_tangent_blocks (flightFrameLogEntry (p t))
      (flightFrameLogEntry (q t)) (J w)
    change (Y (V a),Z (V a) + Y (V b)) =
      (V (fun i => A (J w) (false,i)),V (fun i => A (J w) (true,i)))
    have h₀ : (fun i => A (J w) (false,i)) =
        flightFrameBlocks (flightFrameLogEntry (p t)) (fun j => flightFrameJ (a j)) :=
      funext fun i => (h i).1
    have h₁ : (fun i => A (J w) (true,i)) =
        flightFrameBlocks (flightFrameLogEntry (q t)) (fun j => flightFrameJ (a j)) +
        flightFrameBlocks (flightFrameLogEntry (p t)) (fun j => flightFrameJ (b j)) :=
      funext fun i => (h i).2
    rw [h₀,h₁,map_add,flight_frame_log_extend hU hV hVU hI hp ht hY,
      flight_frame_log_extend hU hV hVU hI hq ht hZ,flight_frame_log_extend hU hV hVU hI hp ht hY]
  have hNeg : flightFrameTangentOp (-Y) (-Z) = -T := by
    apply ContinuousLinearMap.ext
    intro w
    change (-Y w.1, -Z w.1 + -Y w.2) = -(Y w.1,Z w.1 + Y w.2)
    simp only [Prod.neg_mk,neg_add]
  rw [hNeg]
  exact flight_frame_exp_split T A R J hJ hA hT u

end QG.Scalar.Fields
