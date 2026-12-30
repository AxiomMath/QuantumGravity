import QG.Scalar.Fields.Flight.Corrections.FlightFrameDirectUnit

/-! In one exact inverse change, only the two commutator
terms contribute at the current reflected order. -/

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

local notation "direct" => flightFramePlaneDirect
local notation "unitPlane" => flightFramePlaneUnit
local notation "mulPlane" => flightFramePlaneMul
open QG.Geometry.Hamiltonian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {R : E → ℝ → Split} {P Z : E → Split}
  {H : E → Space3 → DensityValues} {C : E → Space3 → Space3 → Mat}
  {W : E → Space3 → Model} {n : ℕ}

theorem flight_frame_delta_principal
    (hI : IsOpen I) (hr : ∀ t ∈ I, ∀ x, 0 < flightFrameInverseSpeed (H t x))
    (hC : ∀ t ∈ I, ∀ x k, k ≠ 0 → Mask k * C t x k * Mask k = C t x k)
    (hZ : ∀ t ∈ I, ∀ s, S * Z t s * S = Z t s)
    (hHam : ∀ t ∈ I, ∀ l, 2 ≤ l → FlightFrameHamiltonian (R t l))
    (hR : FlightFrameSplit I 1 R (fun t x => direct (flightFrameCone (H t x)))
      (direct (fun k => (‖k‖:ℂ))))
    (hP : FlightFrameSplit I (-((n+1:ℕ):ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • (P t - flightFrameUnit))
      (fun t x => flightFramePlaneAnti (H t x) (C t x)) 0)
    (hD : FlightFrameSplit I (-((n+1:ℕ):ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • Z t) W 0) :
    FlightFrameSplit I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • (flightFrameMove (P t) (Z t) (R t l) l - R t l))
      (fun t x k s => if s then -C t x k else 0) 0 := by
  obtain ⟨hVal,hSlope⟩ := flight_frame_unit_split hI (Nat.succ_pos n) hP hD
  have hY := hR.right_unit hVal hSlope hI
  have hLeft := hR.mul hP hI
  have hRight := (hP.turn hI).mul hY hI
  rw [show 1 + -((n+1:ℕ):ℝ) = -(n:ℝ) by push_cast; ring] at hLeft
  rw [show -((n+1:ℕ):ℝ) + 1 = -(n:ℝ) by push_cast; ring] at hRight
  rw [show -((n+1:ℕ):ℝ) = -(n:ℝ) - 1 by push_cast; ring] at hD
  refine ((hLeft.velocity hD hI).add hRight hI).congr ?_ ?_ ?_
  · intro t ht l hl
    exact flight_frame_move_delta (P t) (Z t) (R t l) l (n+1) (hZ t ht) (hHam t ht l hl)
  · intro t ht x k hk
    funext s
    exact ((flight_frame_plane_anti (H t x) (hr t ht x) (C t x) hk (hC t ht x k hk)).2 s).symm
  · intro k _
    funext s
    simp [flightFramePlaneMul,flightFramePlaneTurn]

end QG.Scalar.Fields
