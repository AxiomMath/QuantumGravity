import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateSlots
import QG.Scalar.Fields.Flight.Columns.FlightFramePacketBound
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry
open QG.Scalar.Binding.PressureFillingGateCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Slots" => Component → FourierLp

variable {E : Type*} {K : Set E} {n : ℕ}

theorem flight_frame_rotate_moment (R : Rot) {l B : ℝ} {p : Space3} {u : FourierLp}
    (h : FlightFrameMoment l p n u B) :
    FlightFrameMoment l (R p) n (flightFrameRotateLp R u) B := by
  let g (k : Space3) := (flightFrameOffset l p k)^n • u k
  have hOffset (k : Space3) : flightFrameOffset l (R p) k =
      flightFrameOffset l p (R.symm k) := by
    unfold flightFrameOffset
    rw [← R.symm.norm_map (l⁻¹ • (k - l^2 • R p))]
    simp only [map_smul, map_sub, R.symm_apply_apply]
  refine (FlightFrameMoment.coe_iff (flight_frame_rotate_lp R u)).2 ?_
  change MemLp (fun k => (flightFrameOffset l (R p) k)^n • u (R.symm k)) 2 volume ∧
    lpNorm (fun k => (flightFrameOffset l (R p) k)^n • u (R.symm k)) 2 volume ≤ B
  simp only [hOffset]
  change MemLp (g ∘ R.symm) 2 volume ∧ lpNorm (g ∘ R.symm) 2 volume ≤ B
  refine ⟨h.1.comp_measurePreserving R.symm.measurePreserving, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving h.1.aestronglyMeasurable
    R.symm.measurePreserving, toReal_eLpNorm]
  exact h.2

theorem flight_frame_rotate_packet (K : Set E) (R : Rot) (z : ℂ) (i : Component) :
    FlightFramePacket K (fun _ _ u => flightFrameRotateSlots R (z • u) i) := by
  refine FlightFramePacket.sum (Z := fun j _ _ u =>
    componentRotation R i j • flightFrameRotateLp R ((z • u) j)) ?_
  intro j n A B _ _ hAB
  obtain ⟨N,C,hC,h⟩ := hAB
  let a := componentRotation R i j
  refine ⟨N,C * (‖a‖ * ‖z‖),by positivity,?_⟩
  intro t ht l hl p hp hP u L _ hu
  have hp' : 1/2 ≤ ‖R p‖ := by rwa [R.norm_map]
  have hP' : ‖R p‖ ≤ 2 := by rwa [R.norm_map]
  have hSlot : FlightFrameMoment l p N ((z • u) j) (‖z‖ * L) := (hu j).smul z
  have hMoment := (flight_frame_rotate_moment R hSlot).smul a
  simpa only [mul_assoc] using h t ht hl (R p) hp' hP' hMoment

theorem flight_frame_scale_packet (K : Set E) (z : ℂ) (i : Component) :
    FlightFramePacket K (fun _ _ u => z • u i) := by
  intro n A B _ _ hAB
  obtain ⟨N,C,hC,h⟩ := hAB
  refine ⟨N,C * ‖z‖,by positivity,?_⟩
  intro t ht l hl p hp hP u L _ hu
  simpa only [mul_assoc] using h t ht hl p hp hP ((hu i).smul z)

theorem flight_frame_rotate_test (R : Rot) {v : E → ℝ → (Slots) → Slots}
    (hv : ∀ j, FlightFrameTestBound K n (fun t l u => v t l u j)) (i : Component) :
    FlightFrameTestBound K n (fun t l u => flightFrameRotateSlots R (v t l u) i) := by
  refine FlightFrameTestBound.sum (Z := fun j t l u =>
    componentRotation R i j • flightFrameRotateLp R (v t l u j)) ?_
  intro j
  obtain ⟨N,C,hC,h⟩ := hv j
  let a := componentRotation R i j
  refine ⟨N,‖a‖ * C,by positivity,?_⟩
  intro t ht l hl p hp hP u L hL hu
  rw [norm_smul, (flightFrameRotateLp R).norm_map]
  calc
    _ ≤ ‖a‖ * (C * L * (l⁻¹)^n) := mul_le_mul_of_nonneg_left
      (h t ht hl p hp hP hL hu) (norm_nonneg a)
    _ = _ := by ring

end QG.Scalar.Fields
