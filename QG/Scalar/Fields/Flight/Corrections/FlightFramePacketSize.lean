import QG.Scalar.Fields.Flight.Corrections.FlightFrameSplitPrincipal
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealTest

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "In" => Slots →L[ℂ] amplitudeSpace
local notation "Split" => Bool → Matrix Component Component Op
local notation "Model" => Space3 → Bool → Matrix Component Component ℂ

theorem flight_frame_packet_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I K : Set E} {R : E → ℝ → Split} {F : E → Space3 → Model} {a : Model}
    (V : In) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hR : FlightFrameSplit I 1 R F a)
    {v : E → ℝ → (Slots) → Slots}
    (hv : ∀ i, FlightFramePacket K (fun t l u => v t l u i)) :
    ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      ‖V (v t l u)‖ ≤ C*L ∧
      ‖(l:ℂ)^2 • V (flightFrameRealAct (R t l) (v t l u))‖ ≤ C*L*l^2 := by
  have hAct (s : Bool) (w : E → ℝ → Slots → Slots)
      (hw : ∀ j, FlightFramePacket K (fun t l u => w t l u j)) (i : Component) :
      FlightFramePacket K (fun t l u => flightFrameAct (R t l s) (w t l u) i) :=
    flight_frame_packet_act hI hK hKI (fun r j => ⟨1, _, _, hR s r j⟩) hw i
  have hReal (i : Component) :
      FlightFramePacket K (fun t l u => flightFrameRealAct (R t l) (v t l u) i) :=
    (hAct false v hv i).add
      (hAct true (fun t l u j => flightFrameJ (v t l u j)) (fun j => (hv j).flip) i)
  let family : Bool × Component → E → ℝ → Slots → FourierLp
    | (false, i) => fun t l u => v t l u i
    | (true, i) => fun t l u => flightFrameRealAct (R t l) (v t l u) i
  have hTest : ∀ j, FlightFrameTestBound K 0 (family j)
    | (false, i) => (hv i).bound
    | (true, i) => (hReal i).bound
  obtain ⟨N,D,hD,hBound⟩ := FlightFrameTestBound.collect (r := fun _ => 0) hTest
  let C := max 1 (‖V‖ * D)
  refine ⟨N,C,le_max_left _ _,?_⟩
  intro t ht l hl p hp hp' u L hL hu
  have hNorm (s : Bool) : ‖(fun i : Component => family (s,i) t l u)‖ ≤ D * L := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD hL)).mpr
    intro i
    simpa only [pow_zero, mul_one] using hBound t ht hl p hp hp' hL hu (s,i)
  have hProject (s : Bool) : ‖V (fun i => family (s,i) t l u)‖ ≤ C * L := by
    calc
      _ ≤ ‖V‖ * ‖(fun i : Component => family (s,i) t l u)‖ := V.le_opNorm _
      _ ≤ ‖V‖ * (D * L) := mul_le_mul_of_nonneg_left (hNorm s) (norm_nonneg V)
      _ = (‖V‖ * D) * L := (mul_assoc ..).symm
      _ ≤ C * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL
  refine ⟨hProject false,?_⟩
  have hl₀ : 0 ≤ l := le_trans (by norm_num) hl
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl₀, mul_comm (l^2)]
  exact mul_le_mul_of_nonneg_right (hProject true) (sq_nonneg l)

end QG.Scalar.Fields
