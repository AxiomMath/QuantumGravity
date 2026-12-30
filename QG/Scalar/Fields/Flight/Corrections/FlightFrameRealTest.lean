import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealAct
import QG.Scalar.Fields.Flight.Columns.FlightFramePacketAct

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {P : E → Split} {v : E → ℝ → (Slots) → Slots}

theorem flight_frame_real_packet (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hP : ∀ s, ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a)
    (hv : ∀ j, FlightFramePacket K (fun t l u => v t l u j)) (i : Component) :
    FlightFramePacket K (fun t l u => flightFrameRealAct (P t) (v t l u) i) := by
  have hAct (s : Bool) (w : E → ℝ → Slots → Slots)
      (hw : ∀ j, FlightFramePacket K (fun t l u => w t l u j)) :
      FlightFramePacket K (fun t l u => flightFrameAct (P t s) (w t l u) i) := by
    obtain ⟨F,a,h⟩ := hP s
    exact flight_frame_packet_act hI hK hKI (fun r j => ⟨0,_,_,h r j⟩) hw i
  change FlightFramePacket K (fun t l u =>
    flightFrameAct (P t false) (v t l u) i +
      flightFrameAct (P t true) (fun j => flightFrameJ (v t l u j)) i)
  exact (hAct false v hv).add
    (hAct true (fun t l u j => flightFrameJ (v t l u j)) (fun j => (hv j).flip))

theorem flight_frame_real_test (hK : IsCompact K) (hKI : K ⊆ I)
    (hP : ∀ s, ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a)
    {n : ℕ} (hv : ∀ j, FlightFrameTestBound K n (fun t l u => v t l u j)) (i : Component) :
    FlightFrameTestBound K n (fun t l u => flightFrameRealAct (P t) (v t l u) i) := by
  have hEntry (s : Bool) (j : Component) {X : E → ℝ → Slots → FourierLp}
      (hX : FlightFrameTestBound K n X) :
      FlightFrameTestBound K n (fun t l u => P t s i j (X t l u)) := by
    obtain ⟨F,a,h⟩ := hP s
    obtain ⟨_,he,_⟩ := h i j
    obtain ⟨m,C,hC,hBound⟩ := he.moderate K hK hKI
    obtain ⟨N,D,hD,hTest⟩ := hX
    let M := C * (2:ℝ)^(2*m)
    have hM : 0 ≤ M := mul_nonneg hC (by positivity)
    refine ⟨N,M*D,mul_nonneg hM hD,?_⟩
    intro t ht l hl p hp hp' u B hB hu
    calc
      ‖P t s i j (X t l u)‖ ≤ ‖P t s i j‖ * ‖X t l u‖ := (P t s i j).le_opNorm _
      _ ≤ M * (D * B * (l⁻¹)^n) :=
        mul_le_mul (hBound t ht 2 le_rfl) (hTest t ht hl p hp hp' hB hu) (norm_nonneg _) hM
      _ = M * D * B * (l⁻¹)^n := by simp only [mul_assoc]
  have hFlip (j : Component) :
      FlightFrameTestBound K n (fun t l u => flightFrameJ (v t l u j)) := by
    obtain ⟨N,C,hC,h⟩ := hv j
    refine ⟨N,C,hC,?_⟩
    intro t ht l hl p hp hp' u B hB hu
    simpa only [flight_frame_J.1.2.2.2] using h t ht hl p hp hp' hB hu
  change FlightFrameTestBound K n (fun t l u => (∑ j, P t false i j (v t l u j)) +
    ∑ j, P t true i j (flightFrameJ (v t l u j)))
  exact (FlightFrameTestBound.sum (fun j => hEntry false j (hv j))).add
    (FlightFrameTestBound.sum (fun j => hEntry true j (hFlip j)))

end QG.Scalar.Fields
