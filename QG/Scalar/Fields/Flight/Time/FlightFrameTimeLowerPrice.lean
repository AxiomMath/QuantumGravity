import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGradient
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePacketPrice

/-! Price every value and first-derivative mass packet directly
in negative incident norm on the same translated chart. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

local notation "Slot" => Component ⊕ AuxiliarySlot

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {y : E → Amp}

theorem flight_frame_time_lower_price (B : StationaryEnergy c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) (i : Slot) (j : ℕ) :
    ∃ p : ℕ, ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ {v : Amp}, AmpCore c v →
      ∀ d : Space3 → ℂ,
      (∀ a, derivWeight a d =ᵐ[volume] ⇑(flightFrameTimeGradient B i (y q) a (coordinates 2 v))) →
      ∀ (ξ : Space3) (f : Space3 → ℂ), (∀ k, ‖f k‖ ≤ (1+‖k‖) * ‖d k‖) →
        ‖flightFrameTimePacket f ξ‖ ≤ C * (1+‖ξ‖)^p *
          normAmp (weightedAmp (toAmp c v) (fun k => (bracket k)⁻¹ ^ (j+1))) := by
  choose C hC prices using fun a => flight_frame_time_gradient_price B hI hK hKI hy hc i a j
  obtain ⟨p,D,hD,test⟩ := flight_frame_time_packet_price (2*(j+4)+2)
  refine ⟨p,D * ∑ a, C a,mul_nonneg hD (Finset.sum_nonneg fun a _ => hC a),?_⟩
  intro q hq v hv d hd ξ f hf
  choose g hg bound using fun a => prices a q hq hv
  have h (a) : ⇑(g a) =ᵐ[volume] fun k =>
      (((bracket k)^(2*(j+4)+2))⁻¹ : ℝ) * derivWeight a d k := by
    filter_upwards [hg a,hd a] with k h₁ h₂
    rw [h₁,h₂]
  refine (test d g h ξ f hf).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun a _ => bound a) (by positivity)).trans_eq ?_)
  rw [← Finset.sum_mul]
  ring

end QG.Scalar.Fields
