import QG.Scalar.Fields.Flight.Corrections.FlightFrameConeCancel
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolarMul
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSplitPrincipal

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


local notation "Mask" => flightFrameProjector
local notation "Model" => Space3 → Plane

open QG.Geometry.Hamiltonian

def flightFramePlaneDirect (F : Space3 → ℂ) (k : Space3) (s : Bool) : Mat :=
  if s then 0 else (-Complex.I * F k) • Mask k

def flightFramePlaneAnti (H : DensityValues) (C : Space3 → Mat)
    (k : Space3) (s : Bool) : Mat :=
  if s then -(Complex.I * (flightFrameInverseSpeed H:ℂ) / (2*(‖k‖:ℂ))) • C k else 0

theorem flight_frame_plane_anti (H : DensityValues) (hr : 0 < flightFrameInverseSpeed H)
    (C : Space3 → Mat) {k : Space3} (hk : k ≠ 0) (hP : Mask k * C k * Mask k = C k) :
    let B := flightFramePlaneAnti H C
    let D := flightFramePlaneDirect (flightFrameCone H)
    Mask k * B k true * Mask k = B k true ∧
      ∀ s : Bool, flightFramePlaneMul D B k s +
        flightFramePlaneMul (flightFramePlaneTurn B) D k s = if s then -C k else 0 := by
  intro B D
  let P := Mask k
  let g (p : Space3) : ℂ := -Complex.I * flightFrameCone H p
  let b : ℂ := -(Complex.I * (flightFrameInverseSpeed H:ℂ) / (2*(‖k‖:ℂ)))
  change P * C k * P = C k at hP
  have hSquare : P * P = P := flight_frame_projector_square hk
  have hLeft : P * C k = C k := by
    calc
      _ = P * (P * C k * P) := congrArg (P * ·) hP.symm
      _ = (P * P) * C k * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSquare, hP]
  have hRight : C k * P = C k := by
    calc
      _ = (P * C k * P) * P := congrArg (· * P) hP.symm
      _ = (P * C k) * (P * P) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [hSquare, hP]
  have hB0 : B k false = 0 := rfl
  have hB1 : B k true = b • C k := rfl
  have hD0 : D k false = g k • P := rfl
  have hD1 : D k true = 0 := rfl
  constructor
  · change P * (b • C k) * P = b • C k
    rw [Matrix.mul_smul, Matrix.smul_mul, hP]
  · intro s
    cases s
    · have hDNeg : D (-k) true = 0 := rfl
      simp [flightFramePlaneMul, flightFramePlaneTurn, hB0, hD1, hDNeg]
    · have hMap : (D (-k) false).map conj = conj (g (-k)) • P := by
        apply Matrix.ext
        intro i j
        change conj (g (-k) * Mask (-k) i j) = conj (g (-k)) * P i j
        rw [map_mul]
        exact congrArg (conj (g (-k)) * ·)
          (congrArg (fun L : Mat => L i j) (flight_frame_projector_reflect k))
      have hMul : (g k • P) * (b • C k) = (g k * b) • C k := by
        rw [Matrix.smul_mul, Matrix.mul_smul, hLeft, smul_smul]
      have hMul' : (b • C k) * (conj (g (-k)) • P) = (b * conj (g (-k))) • C k := by
        rw [Matrix.smul_mul, Matrix.mul_smul, hRight, smul_smul]
      have hProducts : flightFramePlaneMul D B k true +
          flightFramePlaneMul (flightFramePlaneTurn B) D k true =
          (g k * b) • C k + -((b * conj (g (-k))) • C k) := by
        simp only [flightFramePlaneMul, flightFramePlaneTurn, Bool.not_true, Bool.false_eq_true,
          ite_false, ite_true, hB0, hB1, hD0, hD1, hMap, Matrix.zero_mul, add_zero, zero_add,
          Matrix.neg_mul, hMul, hMul']
      change flightFramePlaneMul D B k true + flightFramePlaneMul (flightFramePlaneTurn B) D k true = -C k
      rw [hProducts]
      apply Matrix.ext
      intro i j
      change (g k * b) * C k i j + -((b * conj (g (-k))) * C k i j) = -(C k i j)
      have hCancel : C k i j + g k * (b * C k i j) - (b * C k i j) * conj (g (-k)) = 0 := by
        simpa only [g, b, neg_mul] using flight_frame_cone_cancel H hr hk (C k i j)
      linear_combination hCancel

end QG.Scalar.Fields
