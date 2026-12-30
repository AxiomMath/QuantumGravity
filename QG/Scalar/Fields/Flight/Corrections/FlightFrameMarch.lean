import QG.Scalar.Fields.Flight.Corrections.FlightFrameRowTransport
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealTest

/-! Uniform packet and normalized velocity estimates pass through
each exact inverse tangent change at the original exponent. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n : ℕ}

local notation "Pair" => amplitudeSpace × amplitudeSpace

def flightFrameRemainder (U : Out) (A : Split) (l : ℝ) (z : Pair) : Slots :=
  run A (U z.1) - ((l:ℂ)⁻¹)^2 • U z.2

def FlightFrameMarch (K : Set E) (U : Out) (R : E → ℝ → Split) (n : ℕ)
    (v : E → ℝ → (Slots) → Pair) : Prop :=
  (∀ i, FlightFramePacket K (fun t l u => U (v t l u).1 i)) ∧
    ∀ i, FlightFrameTestBound K n (fun t l u =>
      flightFrameRemainder U (R t l) l (v t l u) i)

namespace FlightFrameMarch

variable {G : E → ℝ → Split} {v w : E → ℝ → (Slots) → Pair}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem congr (h : FlightFrameMarch K U G n v)
    (he : ∀ t ∈ K, ∀ l, 2 ≤ l → ∀ u, w t l u = v t l u) :
    FlightFrameMarch K U G n w := by
  constructor
  · intro i
    apply FlightFramePacket.congr (h.1 i)
    exact fun t ht l hl u => congrArg (fun a : Pair => U a.1 i) (he t ht l hl u)
  intro i
  apply FlightFrameTestBound.congr (h.2 i)
  exact fun t ht l hl u =>
    congrArg (fun a => flightFrameRemainder U (G t l) l a i) (he t ht l hl u)

theorem step {C D : E → Split} {T : E → PairOp}
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hG : ∀ t ∈ I, ∀ l, 2 ≤ l → FlightFrameHamiltonian (G t l))
    (hT : ∀ t ∈ I, FlightFrameTransport U (T t) (C t) (D t))
    (hC : ∀ s, ∃ F a, FlightFrameMatrix I 0 (fun t _ => C t s) F a)
    (h : FlightFrameMarch K U
      (fun t l => flightFrameMove (C t) (D t) (G t l) l) n v) :
    FlightFrameMarch K U G n (fun t l u => T t (v t l u)) := by
  constructor
  · intro i
    have hX := flight_frame_real_packet (P := C) (v := fun t l u => U (v t l u).1)
      hI hK hKI hC h.1 i
    exact hX.congr fun t ht l _ u => congrFun ((hT t (hKI ht)).1 (v t l u)) i
  intro i
  have hX := flight_frame_real_test (P := C)
    (v := fun t l u => flightFrameRemainder U (flightFrameMove (C t) (D t) (G t l) l) l (v t l u))
    (n := n) hK hKI hC (fun j => h.2 j) i
  refine hX.congr ?_
  intro t ht l hl u
  exact congrFun (((hT t (hKI ht)).2 _ (hG t (hKI ht) l hl) l).2 (v t l u)) i

end FlightFrameMarch

end QG.Scalar.Fields
