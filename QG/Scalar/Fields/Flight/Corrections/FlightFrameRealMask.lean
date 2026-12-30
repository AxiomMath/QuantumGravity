import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealAct

/-! Compression is preserved when the generator changes by
a real tangent map and its derivative. -/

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

theorem flight_frame_scale_mul (z : ℂ) (A B : Block) : (z • A) * B = z • (A * B) := by
  apply flight_frame_act_ext
  intro u
  rw [flight_frame_act_mul,flight_frame_act_smul,flight_frame_act_smul,flight_frame_act_mul]

theorem flight_frame_mul_scale (z : ℂ) (A B : Block) : A * (z • B) = z • (A * B) := by
  apply flight_frame_act_ext
  intro u
  rw [flight_frame_act_mul,flight_frame_act_smul,flight_frame_act_smul,flight_frame_act_mul,
    (flight_frame_act_linear A (flightFrameAct B u) u z).2]

private theorem mask_mul (A B : Split) (hA : ∀ s, S * A s = A s)
    (hB : ∀ s, B s * S = B s) (s : Bool) :
    S * mix A B s = mix A B s ∧ mix A B s * S = mix A B s := by
  have hF (b) : (B b).map flightFrameFlip * S = (B b).map flightFrameFlip := by
    have h := congrArg (fun M : Block => M.map flightFrameFlip) (hB b)
    simpa only [flight_frame_matrix_flip_mul,flight_frame_screen_op_exact.2.1] using h
  constructor
  · simp only [flightFrameRealMul,Matrix.mul_add,← Matrix.mul_assoc,hA]
  simp only [flightFrameRealMul,Matrix.add_mul,Matrix.mul_assoc,hB,hF]

theorem flight_frame_move_mask {P Z R : Split}
    (hP : ∀ s, S * P s * S = P s)
    (hZ : ∀ s, S * Z s * S = Z s)
    (hR : FlightFrameHamiltonian R) (l : ℝ) (s : Bool) :
    S * flightFrameMove P Z R l s * S = flightFrameMove P Z R l s := by
  have sides {M : Block} (h : S * M * S = M) : S * M = M ∧ M * S = M := by
    constructor
    · calc
        _ = S * (S * M * S) := congrArg (S * ·) h.symm
        _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,flight_frame_screen_op_exact.2.2,h]
    calc
      _ = S * M * S * S := congrArg (· * S) h.symm
      _ = _ := by rw [Matrix.mul_assoc,flight_frame_screen_op_exact.2.2,h]
  have left (b) : S * flightFrameTurn P b = flightFrameTurn P b := by
    cases b <;> simp only [flightFrameTurn,Bool.false_eq_true,ite_false,ite_true,
      Matrix.mul_neg,(sides (hP _)).1]
  let X := mix R P - ((l:ℂ)⁻¹)^2 • Z
  have right (b) : X b * S = X b := by
    have h := mask_mul R P (fun a => (sides (hR.1 a)).1) (fun a => (sides (hP a)).2) b
    simp only [X,Pi.sub_apply,Pi.smul_apply,Matrix.sub_mul,flight_frame_scale_mul,h.2,(sides (hZ b)).2]
  obtain ⟨ha,hb⟩ := mask_mul (flightFrameTurn P) X left right s
  exact (congrArg (· * S) ha).trans hb

theorem flight_frame_real_diff (P : Split) (u v : Slots) (l : ℝ) :
    run P (u - ((l:ℂ)⁻¹)^2 • v) = run P u - ((l:ℂ)⁻¹)^2 • run P v := by
  have h (L : Block) (a b : Slots) (z : ℂ) :
      flightFrameAct L (a - z • b) = flightFrameAct L a - z • flightFrameAct L b := by
    funext i
    simp only [flightFrameAct,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,
      Finset.sum_sub_distrib,Finset.smul_sum]
  have hj : (fun i => flightFrameJ ((u - ((l:ℂ)⁻¹)^2 • v) i)) =
      (fun i => flightFrameJ (u i)) - ((l:ℂ)⁻¹)^2 • (fun i => flightFrameJ (v i)) := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,map_sub,flight_frame_J.2,map_pow,map_inv₀,Complex.conj_ofReal]
  simp only [flightFrameRealAct,hj,h,smul_add]
  abel

end QG.Scalar.Fields
