import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateBand
import QG.Scalar.Fields.Flight.Corrections.FlightFramePacketSize
import QG.Scalar.Fields.Flight.Time.FlightFramePacketRecovery
import QG.Scalar.Fields.Flight.Corrections.FlightFrameWeakPackets

/-! Identify the exact normalized Schur column up to order
forty-two by the strong derivative of the physical field. -/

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


open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
open Canonical

local notation "Model" => Space3 → Plane
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "rot" => flightFrameRotateSlots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Out} {V : In} {I K : Set E} {R : E → ℝ → Split}
  {F : E → Space3 → Model} {a : Model}

private theorem free_march
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hHam : ∀ t ∈ I, ∀ l, 2 ≤ l → FlightFrameHamiltonian (R t l))
    {v : E → ℝ → (Slots) → Slots}
    (hv : ∀ i, FlightFramePacket K (fun t l u => v t l u i)) :
    FlightFrameMarch K U R 109 (fun t l u =>
      (V (v t l u),(l:ℂ)^2 • V (run (R t l) (v t l u)))) := by
  constructor
  · intro i
    have hScreen (j k : Component) :
        ∃ d F a, FlightFramePrincipal I d (fun _ _ => S j k) F a :=
      ⟨0,_,_,flight_frame_screen_matrix hI j k⟩
    have h := flight_frame_packet_act (P := fun _ _ => S) (v := v) hI hK hKI hScreen hv i
    exact h.congr fun t _ l _ u => congrFun (flight_frame_screen_op hU hV (v t l u)).symm i
  intro i
  refine ⟨0,0,le_rfl,?_⟩
  intro t ht l hl _ _ _ u _ _ _
  have h := hHam t (hKI ht) l hl
  have hl' : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  simp only [flightFrameRemainder, h.input hU hV, map_smul, h.screen hU hV,
    smul_smul,← mul_pow,inv_mul_cancel₀ hl',one_pow,one_smul,sub_self,Pi.zero_apply,norm_zero,
    zero_mul,le_refl]

theorem flight_frame_free_recovery {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) :
    ∃ δ > (0:ℝ), ∀ {I K : Set E} {y : E → Amp}
      {R : E → ℝ → Split} {F : E → Space3 → Model} {a : Model},
      IsOpen I → IsCompact K → K ⊆ I →
      (∀ t ∈ K, inBall G.radius (y t) ∧ SmoothEnergy (y t) ∧ xNorm 4 (y t) ≤ δ) →
      (∀ t ∈ I, ∀ l, 2 ≤ l → FlightFrameHamiltonian (R t l)) →
      FlightFrameSplit I 1 R F a →
      (∀ {v : E → ℝ → (Slots) → amplitudeSpace × amplitudeSpace},
      FlightFrameMarch K U R 109 v →
      ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      FlightFrameWeak c (y t) (B.lift (y t))
        (flightFrameRestore c l (v t l u).1) (flightFrameRestore c l (v t l u).2) (C*L*(l⁻¹)^104)) →
      ∀ {v : E → ℝ → (Slots) → Slots},
      (∀ i, FlightFramePacket K (fun t l u => v t l u i)) →
      ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      let w := (l:ℂ)^2 • V (run (R t l) (v t l u))
      normAmp (flightFrameRestore c l w -
        vectorField (G.linearization (y t) (flightFrameRestore c l (V (v t l u))))) ≤
        C*L*(l⁻¹)^42 := by
  obtain ⟨δ,hδ,D,hD,h⟩ := flight_frame_packet_recovery G
  refine ⟨δ,hδ,?_⟩
  intro I K y R F a hI hK hKI hy hHam hR hWeak v hv
  obtain ⟨N,C,hC,h₁⟩ := hWeak (free_march hU hV hI hK hKI hHam hv)
  obtain ⟨m,A,hA,h₂⟩ := flight_frame_packet_size V hI hK hKI hR hv
  let M := max C A
  have hM : 1 ≤ M := hC.trans (le_max_left ..)
  refine ⟨max N m,D*M,one_le_mul_of_one_le_of_one_le hD hM,?_⟩
  intro t ht l hl p hp hp' u L hL hu w
  obtain ⟨hG,hSmooth,hSmall⟩ := hy t ht
  have hBound := h₁ t ht hl p hp hp' hL (u := u) (fun i => (hu i).lower (le_max_left ..))
  obtain ⟨hv',hw⟩ := h₂ t ht hl p hp hp' hL (u := u) (fun i => (hu i).lower (le_max_right ..))
  have hAM : A*L ≤ M*L := mul_le_mul_of_nonneg_right (le_max_right ..) hL
  have hCM : C*L ≤ M*L := mul_le_mul_of_nonneg_right (le_max_left ..) hL
  rw [mul_assoc D M]
  exact h hG hSmooth hSmall 42 hl (mul_nonneg (zero_le_one.trans hM) hL)
    (hv'.trans hAM) (hw.trans (mul_le_mul_of_nonneg_right hAM (sq_nonneg _)))
    (hBound.mono (mul_le_mul_of_nonneg_right hCM (Even.pow_nonneg (by decide) _)))

end QG.Scalar.Fields
