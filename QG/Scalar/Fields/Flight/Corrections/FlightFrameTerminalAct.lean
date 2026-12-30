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


theorem flight_frame_terminal_act {R : Split} (hR : FlightFrameHamiltonian R)
    {l : ℝ} (hl : 2 ≤ l) (F : Block) (hF : S * F = F) (u g : Slots) :
    let q := ((l:ℂ)⁻¹)^2
    let W := (l:ℂ)^2 • flightFrameAct F u + flightFrameAct S g
    let X := flightFrameAct ((l:ℂ)^2 • (Complex.I • R false - F)) u - g
    run R (flightFrameAct S u) - q • (-Complex.I • W) =
      (-Complex.I * q) • flightFrameAct S X +
        flightFrameAct (R true) (fun j => flightFrameJ (u j)) := by
  intro q W X
  let z : ℂ := (l:ℂ)^2
  let A : Slots := flightFrameAct (R false) u
  let J (v : Slots) : Slots := fun j => flightFrameJ (v j)
  have hSquare : S * S = S := flight_frame_screen_op_exact.2.2
  have hLeft : S * R false = R false := by
    calc
      _ = S * (S * R false * S) := congrArg (S * ·) (hR.1 false).symm
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSquare, hR.1 false]
  have hRight (s : Bool) : R s * S = R s := by
    calc
      _ = (S * R s * S) * S := congrArg (· * S) (hR.1 s).symm
      _ = _ := by rw [Matrix.mul_assoc, hSquare, hR.1 s]
  have hRun : run R (flightFrameAct S u) = A + flightFrameAct (R true) (J u) := by
    change flightFrameAct (R false) (flightFrameAct S u) +
      flightFrameAct (R true) (J (flightFrameAct S u)) = A + flightFrameAct (R true) (J u)
    have hFlip : J (flightFrameAct S u) = flightFrameAct S (J u) :=
      (flight_frame_screen_flip u).symm
    rw [hFlip, ← flight_frame_act_mul (R false) S u, ← flight_frame_act_mul (R true) S (J u),
      hRight false, hRight true]
  have hActSub (v w : Slots) : flightFrameAct S (v - w) = flightFrameAct S v - flightFrameAct S w := by
    have hNeg : flightFrameAct S (-w) = -flightFrameAct S w := by
      simpa only [neg_one_smul] using (flight_frame_act_linear S w w (-1:ℂ)).2
    simpa only [sub_eq_add_neg, hNeg] using (flight_frame_act_linear S v (-w) 1).1
  have hX : flightFrameAct S X = z • (Complex.I • A) - W := by
    change flightFrameAct S (flightFrameAct (z • (Complex.I • R false - F)) u - g) =
      z • (Complex.I • A) - (z • flightFrameAct F u + flightFrameAct S g)
    rw [hActSub, ← flight_frame_act_mul, flight_frame_mul_scale, Matrix.mul_sub,
      flight_frame_mul_scale, hLeft, hF, flight_frame_act_smul, flight_frame_act_sub,
      flight_frame_act_smul, smul_sub z (Complex.I • A) (flightFrameAct F u), sub_sub]
  have hqz : q * z = 1 := by
    change ((l:ℂ)⁻¹)^2 * (l:ℂ)^2 = 1
    rw [← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)), one_pow]
  have hScalar : (-Complex.I * q) * z * Complex.I = 1 := by
    calc
      _ = -(Complex.I * Complex.I) * (q * z) := by ring
      _ = _ := by rw [hqz, Complex.I_mul_I, neg_neg, mul_one]
  change run R (flightFrameAct S u) - q • (-Complex.I • W) =
    (-Complex.I * q) • flightFrameAct S X + flightFrameAct (R true) (J u)
  rw [hRun, hX, smul_sub (-Complex.I * q) (z • (Complex.I • A)) W,
    smul_smul (-Complex.I * q) z (Complex.I • A), smul_smul ((-Complex.I * q) * z) Complex.I A,
    hScalar, one_smul, smul_smul q (-Complex.I) W, mul_comm q (-Complex.I)]
  abel

end QG.Scalar.Fields
