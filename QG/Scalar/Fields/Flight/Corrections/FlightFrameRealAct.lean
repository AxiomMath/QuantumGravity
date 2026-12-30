import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenDual
import QG.Scalar.Fields.Flight.Columns.FlightFrameActDual

/-! Direct and reflected columns of a physical real operator.
The turn conjugates by multiplication by i. It inverts each
exponential of a purely antilinear correction. -/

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

def flightFrameRealAct (A : Split) (u : Slots) : Slots :=
  flightFrameAct (A false) u + flightFrameAct (A true) (fun i => flightFrameJ (u i))

def flightFrameRealMul (A B : Split) (s : Bool) : Block :=
  A false * B s + A true * (B (!s)).map flightFrameFlip

def flightFrameTurn (A : Split) (s : Bool) : Block := if s then -A s else A s

def FlightFrameHamiltonian (R : Split) : Prop :=
  (∀ s, S * R s * S = R s) ∧ (R false)ᴴ = -R false ∧ (R true)ᴴ.map flightFrameFlip = R true

def flightFrameMove (P Z R : Split) (l : ℝ) : Split :=
  flightFrameRealMul (flightFrameTurn P) (flightFrameRealMul R P - ((l:ℂ)⁻¹)^2 • Z)

theorem flight_frame_real_mul (A B : Split) (u : Slots) :
    flightFrameRealAct (flightFrameRealMul A B) u =
      flightFrameRealAct A (flightFrameRealAct B u) := by
  let J (w : Slots) := fun i => flightFrameJ (w i)
  have hJ (w v : Slots) : J (w+v) = J w + J v :=
    funext fun i => map_add flightFrameJ (w i) (v i)
  have hJJ (w : Slots) : J (J w) = w := funext fun i => flight_frame_J.1.2.2.1 _
  have hF (M : Block) (v : Slots) : J (flightFrameAct M v) =
      flightFrameAct (M.map flightFrameFlip) (J v) := funext (flight_frame_act_flip M v)
  have hAdd (M : Block) (v w : Slots) := (flight_frame_act_linear M v w 1).1
  change flightFrameAct (flightFrameRealMul A B false) u +
      flightFrameAct (flightFrameRealMul A B true) (J u) =
    flightFrameAct (A false) (flightFrameAct (B false) u + flightFrameAct (B true) (J u)) +
      flightFrameAct (A true) (J (flightFrameAct (B false) u + flightFrameAct (B true) (J u)))
  simp only [flightFrameRealMul,Bool.not_false,Bool.not_true,flight_frame_act_add,
    flight_frame_act_mul,hAdd,hJ,hF,hJJ]
  abel

theorem flight_frame_turn (A : Split) (u : Slots) :
    flightFrameRealAct (flightFrameTurn A) u =
      -Complex.I • flightFrameRealAct A (Complex.I • u) := by
  have hJ : (fun i => flightFrameJ ((Complex.I • u) i)) =
      -Complex.I • (fun i => flightFrameJ (u i)) := by
    funext i
    simp only [Pi.smul_apply,flight_frame_J.2,Complex.conj_I]
  have hSmul (M : Block) (v : Slots) (z : ℂ) := (flight_frame_act_linear M v v z).2
  have hNeg (M : Block) (v : Slots) : flightFrameAct (-M) v = -flightFrameAct M v := by
    rw [← neg_one_smul ℂ M,flight_frame_act_smul,neg_one_smul]
  simp only [flightFrameRealAct,flightFrameTurn,Bool.false_eq_true,ite_false,ite_true,
    hJ,hSmul,hNeg,smul_add,smul_smul,mul_neg,neg_mul,Complex.I_mul_I,neg_neg,
    one_smul,neg_one_smul]

theorem flight_frame_real_move (P Z R : Split) (l : ℝ) (u : Slots) :
    flightFrameRealAct (flightFrameMove P Z R l) u =
      flightFrameRealAct (flightFrameTurn P) (flightFrameRealAct R (flightFrameRealAct P u) -
        ((l:ℂ)⁻¹)^2 • flightFrameRealAct Z u) := by
  rw [flightFrameMove,flight_frame_real_mul,← flight_frame_real_mul R]
  congr 1
  simp only [flightFrameRealAct,Pi.sub_apply,Pi.smul_apply,flight_frame_act_sub,
    flight_frame_act_smul,smul_add]
  abel

theorem FlightFrameHamiltonian.screen {A : Split} (h : FlightFrameHamiltonian A)
    {U : Out} {V : In} (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) (v : Slots) :
    U (V (flightFrameRealAct A v)) = flightFrameRealAct A v := by
  have hM (s) : S * A s = A s := by
    calc
      _ = S * (S * A s * S) := congrArg (S * ·) (h.1 s).symm
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,flight_frame_screen_op_exact.2.2,h.1 s]
  rw [← flight_frame_screen_op hU hV,flightFrameRealAct,(flight_frame_act_linear _ _ _ 1).1,
    ← flight_frame_act_mul,← flight_frame_act_mul,hM,hM]

theorem FlightFrameHamiltonian.symmetry {A : Split} (h : FlightFrameHamiltonian A)
    {U : Out} {V : In} (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) (u v : Slots) :
    (⟪V u,V (flightFrameRealAct A v)⟫_ℂ).im =
    (⟪V v,V (flightFrameRealAct A u)⟫_ℂ).im := by
  rw [← flight_frame_screen_dual hU hV,← flight_frame_screen_dual hU hV,
    h.screen hU hV,h.screen hU hV]
  exact (flight_frame_act_dual (A false) (A true)).2 h.2 u v

end QG.Scalar.Fields
