import QG.Scalar.Fields.Flight.Columns.FlightFramePacketBound
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrix
import QG.Scalar.Fields.Flight.Columns.FlightFrameAct

/-! Carry packet tests through a matrix with possibly different
degrees on the different entries. -/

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

local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

open scoped Topology

local notation "Slots" => Component → FourierLp
local notation "Wave" => E → ℝ → (Slots) → FourierLp

variable {X Y : E → ℝ → (Slots) → FourierLp} {m n : ℕ}

variable {ι κ : Type*} [Fintype κ]
  {P : E → ℝ → Matrix ι κ (Op)}
  {v : E → ℝ → (Slots) → κ → FourierLp}

theorem flight_frame_packet_act (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hP : ∀ i j, ∃ d F a, FlightFramePrincipal I d (fun t l => P t l i j) F a)
    (hv : ∀ j, FlightFramePacket K (fun t l u => v t l u j)) (i : ι) :
    FlightFramePacket K (fun t l u => flightFrameAct (P t l) (v t l u) i) := by
  unfold flightFrameAct
  apply FlightFramePacket.sum
  intro j
  obtain ⟨_,_,_,_,h,_⟩ := hP i j
  exact (hv j).operate h hI hK hKI

theorem FlightFrameMatrix.test {Q : E → Space3 → Space3 → Matrix ι κ ℂ} {q : Space3 → Matrix ι κ ℂ}
    (hP : FlightFrameMatrix I d P Q q) (hK : IsCompact K) (hKI : K ⊆ I)
    (he : ∀ i j, FlightFrameApproximation K n (fun t l => P t l i j) 0)
    (hv : ∀ j, FlightFramePacket K (fun t l u => v t l u j)) (i : ι) :
    FlightFrameTestBound K n (fun t l u => flightFrameAct (P t l) (v t l u) i) := by
  unfold flightFrameAct
  apply FlightFrameTestBound.sum
  intro j
  obtain ⟨_,h,_⟩ := hP i j
  have hZ : FlightFrameModerate K 0 := .of_bound le_rfl (by simp)
  have htest := hv j (h.moderate K hK hKI) hZ (he i j)
  simpa only [Pi.zero_apply,zero_apply,sub_zero] using htest

end QG.Scalar.Fields
