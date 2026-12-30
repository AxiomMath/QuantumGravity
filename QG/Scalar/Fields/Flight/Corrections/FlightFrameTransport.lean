import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealMask
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentRotate
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentSymmetry

/-! Exact change of generator. Pairing with the actual exponential
preserves the Hamiltonian identity and carries the residual through
the same map as the packet. -/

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

def FlightFrameTransport (U : Out) (T : PairOp) (P Z : Split) : Prop :=
  (∀ u : amplitudeSpace × amplitudeSpace, U (T u).1 = run P (U u.1)) ∧
    ∀ R, FlightFrameHamiltonian R → ∀ l : ℝ,
      FlightFrameHamiltonian (flightFrameMove P Z R l) ∧
      ∀ u : amplitudeSpace × amplitudeSpace,
        run R (U (T u).1) - ((l:ℂ)⁻¹)^2 • U (T u).2 =
          run P (run (flightFrameMove P Z R l) (U u.1) - ((l:ℂ)⁻¹)^2 • U u.2)

theorem flight_frame_transport
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u)
    (hA : ∀ u v, (⟪u,A v⟫_ℂ).im = (⟪v,A u⟫_ℂ).im)
    (hB : ∀ u v, (⟪u,B v⟫_ℂ).im = (⟪v,B u⟫_ℂ).im)
    (hi : ∀ u, A (Complex.I • u) = -Complex.I • A u)
    (hP : ∀ s, S * P s * S = P s) (hZ : ∀ s, S * Z s * S = Z s)
    (hRead : ∀ u : Slots,
      let T := NormedSpace.exp (flightFrameTangentOp (-A) (-B))
      run P u = U (T (V u,0)).1 ∧ run Z u = U (T (V u,0)).2) :
    FlightFrameTransport U (NormedSpace.exp (flightFrameTangentOp (-A) (-B))) P Z := by
  let T := NormedSpace.exp (flightFrameTangentOp (-A) (-B))
  let X := NormedSpace.exp (-A)
  let Y := NormedSpace.exp A
  let D := fun u => (T (u,0)).2
  have hTri (u v : amplitudeSpace) : T (u,v) = (X u,D u + X v) :=
    (flight_frame_tangent_rotate A B hi u v).1
  have hX (u : Slots) : run P u = U (X (V u)) :=
    (hRead u).1.trans (congrArg (fun t => U t.1) (hTri (V u) 0))
  have hD (u : Slots) : run Z u = U (D (V u)) := (hRead u).2
  have hY (u : Slots) : run (flightFrameTurn P) u = U (Y (V u)) := by
    rw [flight_frame_turn,hX,map_smul,← map_smul U]
    exact congrArg U (flight_frame_tangent_rotate A B hi (V u) 0).2.2.2.symm
  have hXY (u) : X (Y u) = u := (flight_frame_tangent_rotate A B hi u 0).2.1
  have hPair (u v) := flight_frame_tangent_symmetry (-A) (-B)
    (fun w z => by simp only [neg_apply,inner_neg_right,Complex.neg_im,hA w z])
    (fun w z => by simp only [neg_apply,inner_neg_right,Complex.neg_im,hB w z]) (u,0) (v,0)
  have hSym (u v) : (⟪X u,X v⟫_ℂ).im = (⟪u,v⟫_ℂ).im ∧
      (⟪X u,D v⟫_ℂ).im = (⟪X v,D u⟫_ℂ).im := by
    have h := hPair u v
    change (⟪(T (u,0)).1,(T (v,0)).1⟫_ℂ).im = _ ∧
      (⟪(T (u,0)).1,(T (v,0)).2⟫_ℂ).im + (⟪(T (u,0)).2,(T (v,0)).1⟫_ℂ).im = _ at h
    simp only [hTri,map_zero,add_zero,inner_zero_left,inner_zero_right,Complex.zero_im] at h
    refine ⟨h.1,?_⟩
    have h' := h.2
    have he : (⟪D u,X v⟫_ℂ).im = -(⟪X v,D u⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) (D u) (X v)
    rw [he,← sub_eq_add_neg] at h'
    exact sub_eq_zero.mp h'
  have hDual (u v) : (⟪u,Y v⟫_ℂ).im = (⟪X u,v⟫_ℂ).im := by
    rw [← (hSym u (Y v)).1,hXY]
  constructor
  · rintro ⟨u,v⟩
    change U (T (u,v)).1 = run P (U u)
    rw [hX,hVU,hTri]
  intro R hR l
  let G := flightFrameMove P Z R l
  let e : ℂ := ((l:ℂ)⁻¹)^2
  let W (u : Slots) := run R (run P u) - e • run Z u
  have hG (u : Slots) : run G u = U (Y (V (W u))) :=
    (flight_frame_real_move P Z R l u).trans (hY _)
  have hW (u : Slots) : U (V (W u)) = W u := by
    simp only [W,map_sub,map_smul,hR.screen hU hV,hD,hVU]
  have hApply (u : Slots) : run P (run G u) = W u := by
    rw [hX,hG,hVU,hXY,hW]
  constructor
  · refine ⟨flight_frame_move_mask hP hZ hR l,
      (flight_frame_act_dual (G false) (G true)).1 ?_⟩
    have hForm (u v : Slots) :
        (∑ i, ⟪u i,run G v i⟫_ℂ).im =
          (⟪X (V u),V (run R (run P v))⟫_ℂ).im - (l⁻¹)^2 * (⟪X (V u),D (V v)⟫_ℂ).im := by
      rw [hG,flight_frame_screen_dual hU hV,hDual]
      have he : e = (((l⁻¹)^2:ℝ):ℂ) := by simp only [e,Complex.ofReal_pow,Complex.ofReal_inv]
      simp only [W,map_sub,map_smul,hD,hVU,inner_sub_right,Complex.sub_im]
      rw [inner_smul_right (𝕜 := ℂ) (X (V u)) (D (V v)) e,he,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    intro u v
    have h := hR.symmetry hU hV (run P u) (run P v)
    rw [show V (run P u) = X (V u) by rw [hX,hVU],
      show V (run P v) = X (V v) by rw [hX,hVU]] at h
    exact (hForm u v).trans ((congrArg₂ (· - ·) h
      (congrArg ((l⁻¹)^2 * ·) (hSym (V u) (V v)).2)).trans (hForm v u).symm)
  rintro ⟨u,v⟩
  change run R (U (T (u,v)).1) - e • U (T (u,v)).2 =
    run P (run G (U u) - ((l:ℂ)⁻¹)^2 • U v)
  rw [flight_frame_real_diff,hApply,hTri]
  simp only [W,hX,hD,hVU,map_add,smul_add,e,sub_add_eq_sub_sub]

end QG.Scalar.Fields
