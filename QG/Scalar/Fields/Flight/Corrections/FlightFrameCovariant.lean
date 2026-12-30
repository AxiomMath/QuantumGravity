import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateMatrix
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateAnti

/-! Initial covariance is recovered by a finite accuracy
comparison. Each of the twenty reflected coefficients can be
read before exhausting the forty-two powers. -/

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


local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3

open QG.Scalar.Binding.PressureFillingGateCovariance
local notation "rot" => flightFrameRotateSlots

def FlightFrameRadial (F : Space3 → Space3 → Mat) : Prop :=
  ∀ (O : Rot) x, ∀ k ∈ Metric.sphere (0:Space3) 1, ∀ w : Fibre,
    (F (O x) (O k)).mulVec ((componentRotation O).mulVec w) =
      (componentRotation O).mulVec ((F x k).mulVec w)

def FlightFrameCovariant {E : Type*} (R : E → ℝ → Split) (t : E) : Prop :=
  ∀ (O : Rot) (v : E → ℝ → (Slots) → Slots),
    (∀ i, FlightFramePacket {t} (fun q l u => v q l u i)) →
    (∀ i, FlightFramePacket {t} (fun q l u => flightFrameRotateSlots O (v q l u) i)) →
    ∀ i, FlightFrameTestBound {t} 42 (fun q l u =>
      run (R q l) (flightFrameRotateSlots O (v q l u)) i -
        flightFrameRotateSlots O (run (R q l) (v q l u)) i)

theorem FlightFrameCovariant.radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {R : E → ℝ → Split} {C : E → Space3 → Space3 → Mat}
    {t : E} {n : ℕ} (h : FlightFrameCovariant R t)
    (hI : IsOpen I) (ht : t ∈ I) (hn : n < 20)
    (hC : FlightFrameMatrix I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • R t l true) C 0) :
    FlightFrameRadial (C t) := by
  intro O x k hk w
  refine hC.rotate hI ht O ?_ x k (mem_sphere_zero_iff_norm.mp hk) w
  refine flight_frame_rotate_anti (A := R) (n := 42) (m := 2*(n+1)) (by omega) O ?_
  intro z
  refine h O (fun _ _ u j => flightFrameJ (z • u j))
    (fun j => (flight_frame_scale_packet {t} z j).flip) ?_
  intro i
  refine (flight_frame_rotate_packet {t} O z i).flip.congr ?_
  intro q _ l _ u
  exact congrFun (flight_frame_rotate_mate O (z • u)).symm i

end QG.Scalar.Fields
