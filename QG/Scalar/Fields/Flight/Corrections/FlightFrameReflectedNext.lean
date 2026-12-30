import QG.Scalar.Fields.Flight.Corrections.FlightFrameTranspose
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealMask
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

theorem flight_frame_reflected_next (hI : IsOpen I)
    (hA : FlightFrameMatrix I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • A t l) C 0)
    (hB : FlightFrameMatrix I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • (B t l - A t l)) (-C) 0) :
    ∃ D, FlightFrameMatrix I (-((n+1:ℕ):ℝ))
      (fun t l => (l:ℂ)^(2*(n+1+1)) • B t l) D 0 := by
  have hCancel : FlightFrameMatrix I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • B t l) 0 0 := by
    refine (hA.add hB hI).congr ?_ ?_ ?_
    · intro t _ l _
      rw [← smul_add ((l:ℂ)^(2*(n+1))) (A t l) (B t l - A t l),
        add_comm (A t l), sub_add_cancel]
    · intro t _ x k _
      change (0 : Mat) = C t x k + -C t x k
      exact (add_neg_cancel _).symm
    · intro k _
      change (0 : Mat) = 0 + 0
      exact (zero_add _).symm
  obtain ⟨D, hD⟩ := hCancel.tail
  have hDegree : -(n:ℝ) - 1 = -((n+1:ℕ):ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [hDegree] at hD
  refine ⟨D, hD.congr ?_ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)⟩
  intro t _ l _
  rw [smul_smul, ← pow_add, show 2*(n+1+1) = 2+2*(n+1) by omega]

theorem flight_frame_reflected_symmetric (hI : IsOpen I)
    (hA : FlightFrameMatrix I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • A t l) C 0)
    (hR : ∀ t ∈ I, ∀ l, 2 ≤ l →
      S * A t l * S = A t l ∧ (A t l)ᴴ.map flightFrameFlip = A t l) :
    (∀ t ∈ I, ∀ x, ∀ k ∈ Metric.sphere (0:Space3) 1, (C t x (-k))ᵀ = C t x k) ∧
    ∀ t ∈ I, ∀ x k, k ≠ 0 → flightFrameProjector k * C t x k * flightFrameProjector k = C t x k := by
  refine flight_frame_transpose hI hA ?_
  intro t ht l hl
  let z : ℂ := (l:ℂ)^(2*(n+1))
  obtain ⟨hMask, hDual⟩ := hR t ht l hl
  change S * (z • A t l) * S = z • A t l ∧
    ((z • A t l)ᴴ).map flightFrameFlip = z • A t l
  constructor
  · rw [flight_frame_mul_scale, flight_frame_scale_mul, hMask]
  · apply Matrix.ext
    intro i j
    change flightFrameFlip (star (z • A t l j i)) = z • A t l i j
    rw [star_smul, flight_frame_flip_scale, Complex.star_def, starRingEnd_self_apply]
    exact congrArg (z • ·) (congrArg (fun M : Block => M i j) hDual)

end QG.Scalar.Fields
