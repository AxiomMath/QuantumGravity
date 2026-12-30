import QG.Scalar.Fields.Flight.Corrections.FlightFrameStage
import QG.Scalar.Fields.Flight.Corrections.FlightFrameMarch
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTerminalAct
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTerminalTest
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolynomialTest

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.TensorTests QG.Scalar.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Split" => Bool → Block
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "S" => flightFrameScreenOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {R : E → ℝ → Split} {H : E → Space3 → DensityValues}
  {G C : E → Space3 → Space3 → Mat} {n : ℕ}

theorem FlightFrameStage.terminal {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (h : FlightFrameStage I n R H G C) :
    ∃ F : Component → Component → Fin (n+1) → E → Symbol,
      (∀ i j r, FlightFrameSeparable I (F i j r) 0) ∧
      (∀ i j, ∀ t ∈ I, ∀ x k, k ≠ 0 → F i j 0 t x k = G t x k i j) ∧
      ∀ m : ℕ, m ≤ 2*(n+1) → FlightFrameMarch K U R m (fun t l u =>
        (V u,-Complex.I • V (flightFrameGeneratorOp l (fun x => flightFrameCone (H t x))
          (fun i j r => F i j r t) u))) := by
  obtain ⟨hHam,_,hCorrection,hReflected⟩ := h
  let frequency (t : E) (l : ℝ) := flightFrameFrequencyOp (fun x => flightFrameCone (H t x)) l
  let A (t : E) (l : ℝ) := (l : ℂ)^2 • (Complex.I • R t l false - frequency t l)
  obtain ⟨F,hSep,hLeading,hPolynomial⟩ :=
    flight_frame_polynomial_test hK hKI (A := A) hCorrection n
  let g (t : E) (l : ℝ) (u : Slots) : Slots := fun i =>
    ∑ j, flightFrameWindowSeriesOp l (fun r => F i j r t) (u j)
  let generator (t : E) (l : ℝ) (u : Slots) :=
    flightFrameGeneratorOp l (fun x => flightFrameCone (H t x)) (fun i j r => F i j r t) u
  let X (t : E) (l : ℝ) (u : Slots) := flightFrameAct (A t l) u - g t l u
  have hDirect (i : Component) : FlightFrameTestBound K (2*(n+1)) (fun t l u => X t l u i) :=
    hPolynomial i
  have hReflectedTest (i : Component) : FlightFrameTestBound K (2*(n+1)) (fun t l u =>
      flightFrameAct (R t l true) (fun j => flightFrameJ (u j)) i) :=
    flight_frame_reflected_test hK hKI (A := fun t l => R t l true) (n := n+1) hReflected i
  have hFrequency (t : E) (l : ℝ) : S * frequency t l = frequency t l := by
    unfold frequency flightFrameFrequencyOp
    rw [← Matrix.mul_assoc, flight_frame_screen_op_exact.2.2]
  have hScreen (i j : Component) :
      ∃ d F a, FlightFramePrincipal I d (fun _ _ => S i j) F a :=
    ⟨0,_,_,flight_frame_screen_matrix hI i j⟩
  refine ⟨F,hSep,hLeading,?_⟩
  intro m hm
  constructor
  · intro i
    have hPacket := flight_frame_packet_act (P := fun _ _ => S) (v := fun _ _ u => u)
      hI hK hKI hScreen (fun j => FlightFramePacket.slot j) i
    exact hPacket.congr fun _ _ _ _ u => congrFun (flight_frame_screen_op hU hV u).symm i
  · intro i
    refine (((flight_frame_terminal_test hI hK hKI hDirect i).add (hReflectedTest i)).lower hm).congr ?_
    intro t ht l hl u
    have hGen : U (V (generator t l u)) =
        (l : ℂ)^2 • flightFrameAct (frequency t l) u + flightFrameAct S (g t l u) := by
      rw [← flight_frame_screen_op hU hV (generator t l u)]
      exact flight_frame_frequency_action (fun i j r => F i j r t) u
    have hEq : flightFrameRemainder U (R t l) l (V u, -Complex.I • V (generator t l u)) =
        (-Complex.I * ((l : ℂ)⁻¹)^2) • flightFrameAct S (X t l u) +
          flightFrameAct (R t l true) (fun j => flightFrameJ (u j)) := by
      unfold flightFrameRemainder
      rw [← flight_frame_screen_op hU hV u, U.map_smul, hGen]
      exact flight_frame_terminal_act (hHam t (hKI ht) l hl)
        hl (frequency t l) (hFrequency t l) u (g t l u)
    exact congrFun hEq i

end QG.Scalar.Fields
