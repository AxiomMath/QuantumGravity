import QG.Scalar.Fields.Flight.Corrections.FlightFrameMoveDelta
import QG.Scalar.Fields.Flight.Corrections.FlightFrameMatrixPowers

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {A B F : E → ℝ → Block} {C H : E → Space3 → Space3 → Mat} {n : ℕ}

theorem flight_frame_direct_next (hI : IsOpen I)
    (hA : FlightFrameMatrix I 0
      (fun t l => (l:ℂ)^2 • (Complex.I • A t l - F t l)) H 0)
    (hB : FlightFrameMatrix I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • (B t l - A t l)) 0 0) :
    FlightFrameMatrix I 0
      (fun t l => (l:ℂ)^2 • (Complex.I • B t l - F t l)) H 0 := by
  have hDelta : FlightFrameMatrix I 0 (fun t l => (l:ℂ)^2 • (B t l - A t l)) 0 0 := by
    by_cases hn : n = 0
    · simpa only [hn, Nat.cast_zero, neg_zero] using hB
    · intro i j
      have hd := (hB i j).delay (Nat.pos_of_ne_zero hn)
      rw [neg_add_cancel] at hd
      refine hd.congr ?_ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
      intro t _ l hl
      have hl₀ : (l:ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hl).ne'
      have hp : (l:ℂ)^(2*(n+1)) = (l:ℂ)^(2*n) * (l:ℂ)^2 := by
        rw [Nat.mul_add, pow_add, Nat.mul_one]
      simp only [Matrix.smul_apply, smul_smul, hp, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hl₀, one_pow, one_mul]
  refine (hA.add (hDelta.scale hI Complex.I) hI).congr ?_ ?_ ?_
  · intro t _ l _
    simp only [smul_sub, smul_smul, mul_comm Complex.I ((l:ℂ)^2)]
    abel
  · intro t _ x k _
    simp
  · intro k _
    simp

end QG.Scalar.Fields
