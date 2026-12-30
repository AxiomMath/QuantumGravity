import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealMask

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

def flightFrameUnit (s : Bool) : Block := if s then 0 else S

theorem flight_frame_move_delta (P Z R : Split) (l : ℝ) (n : ℕ)
    (hZ : ∀ s, S * Z s * S = Z s) (hR : FlightFrameHamiltonian R) :
    let e := ((l:ℂ)⁻¹)^2
    let a := (l:ℂ)^(2*n)
    let Y := mix R P - e • Z
    let B := a • (P - flightFrameUnit)
    a • (flightFrameMove P Z R l - R) =
      (mix R B - e • (a • Z)) + mix (flightFrameTurn B) Y := by
  intro e a Y B
  have hSide {M : Block} (h : S * M * S = M) : S * M = M ∧ M * S = M := by
    constructor
    · calc
        S * M = S * (S * M * S) := congrArg (S * ·) h.symm
        _ = M := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, flight_frame_screen_op_exact.2.2, h]
    · calc
        M * S = S * M * S * S := congrArg (· * S) h.symm
        _ = M := by rw [Matrix.mul_assoc, flight_frame_screen_op_exact.2.2, h]
  have hFlipZero : (0 : Block).map flightFrameFlip = 0 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
  have hRightUnit : mix R flightFrameUnit = R := by
    funext b
    cases b <;> simp [flightFrameRealMul, flightFrameUnit, hFlipZero,
      flight_frame_screen_op_exact.2.1, (hSide (hR.1 false)).2, (hSide (hR.1 true)).2]
  have hLeftY (b : Bool) : S * Y b = Y b := by
    simp only [Y, Pi.sub_apply, Pi.smul_apply, flightFrameRealMul, Matrix.mul_sub,
      Matrix.mul_add, ← Matrix.mul_assoc, flight_frame_mul_scale,
      (hSide (hR.1 false)).1, (hSide (hR.1 true)).1, (hSide (hZ b)).1]
  have hLeftUnit : mix flightFrameUnit Y = Y := by
    funext b
    simp [flightFrameRealMul, flightFrameUnit, hLeftY]
  have hUnitTurn : flightFrameTurn flightFrameUnit = flightFrameUnit := by
    funext b
    cases b <;> simp [flightFrameTurn, flightFrameUnit]
  have hFlipSub (M N : Block) :
      (M - N).map flightFrameFlip = M.map flightFrameFlip - N.map flightFrameFlip := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
  have hFlipScale (z : ℂ) (M : Block) :
      (z • M).map flightFrameFlip = conj z • M.map flightFrameFlip := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.smul_apply, flight_frame_flip_scale]
  have hTurn (z : ℂ) (A C : Split) :
      flightFrameTurn (z • (A - C)) = z • (flightFrameTurn A - flightFrameTurn C) := by
    funext b
    cases b with
    | false => rfl
    | true =>
      simp only [flightFrameTurn, ite_true, Pi.smul_apply, Pi.sub_apply, smul_sub, smul_neg]
      abel
  have hMixLeft (z : ℂ) (A C D : Split) :
      mix (z • (A - C)) D = z • (mix A D - mix C D) := by
    funext b
    simp only [flightFrameRealMul, Pi.smul_apply, Pi.sub_apply, Matrix.sub_mul,
      flight_frame_scale_mul, smul_sub, smul_add]
    abel
  have hMixRight (z : ℂ) (hz : conj z = z) (D A C : Split) :
      mix D (z • (A - C)) = z • (mix D A - mix D C) := by
    funext b
    simp only [flightFrameRealMul, Pi.smul_apply, Pi.sub_apply, hFlipSub, hFlipScale, hz,
      Matrix.mul_sub, flight_frame_mul_scale, smul_sub, smul_add]
    abel
  have ha : conj a = a := by simp only [a, map_pow, Complex.conj_ofReal]
  have hScale : e • (a • Z) = a • (e • Z) := by
    rw [smul_smul, smul_smul, mul_comm e a]
  change a • (mix (flightFrameTurn P) Y - R) =
    (mix R (a • (P - flightFrameUnit)) - e • (a • Z)) +
      mix (flightFrameTurn (a • (P - flightFrameUnit))) Y
  rw [hMixRight a ha R P flightFrameUnit, hRightUnit, hTurn, hUnitTurn, hMixLeft,
    hLeftUnit, hScale, ← smul_sub a (mix R P - R) (e • Z),
    ← smul_add a (mix R P - R - e • Z) (mix (flightFrameTurn P) Y - Y)]
  apply congrArg (a • ·)
  change mix (flightFrameTurn P) Y - R =
    (mix R P - R - e • Z) + (mix (flightFrameTurn P) Y - (mix R P - e • Z))
  abel

end QG.Scalar.Fields
