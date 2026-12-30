import QG.Scalar.Fields.Flight.Corrections.FlightFrameDiagonal
import QG.Scalar.Fields.Flight.Corrections.FlightFrameMatrixPowers
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneAnti
import QG.Scalar.Fields.Flight.Corrections.FlightFrameMovePrincipal

/-! The degree-one diagonal, first direct remainder and current
reflected order are tracked in the same projected coordinates. -/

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
open QG.Geometry.Hamiltonian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {R : E → ℝ → Split} {P Z : E → Split}
  {H : E → Space3 → DensityValues} {C : E → Space3 → Space3 → Mat}
  {W : E → Space3 → Model} {n : ℕ}

variable {G : E → Space3 → Space3 → Mat}

def FlightFrameStage (I : Set E) (n : ℕ) (R : E → ℝ → Split)
    (H : E → Space3 → DensityValues) (G C : E → Space3 → Space3 → Mat) : Prop :=
  (∀ t ∈ I, ∀ l, 2 ≤ l → FlightFrameHamiltonian (R t l)) ∧
    FlightFrameSplit I 1 R (fun t x => direct (flightFrameCone (H t x)))
      (direct (fun k => (‖k‖:ℂ))) ∧
    FlightFrameMatrix I 0
      (fun t l => (l:ℂ)^2 • (Complex.I • R t l false -
        flightFrameFrequencyOp (fun x => flightFrameCone (H t x)) l)) G 0 ∧
    FlightFrameMatrix I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • R t l true) C 0

theorem flight_frame_stage (hI : IsOpen I)
    (hF : FlightFrameDegree I 1 (fun t x => flightFrameCone (H t x))
      (fun k => (‖k‖:ℂ)))
    (hHam : ∀ t ∈ I, ∀ l, 2 ≤ l → FlightFrameHamiltonian (R t l))
    (hR : FlightFrameSplit I 1 R (fun t x => direct (flightFrameCone (H t x)))
      (direct (fun k => (‖k‖:ℂ)))) :
    ∃ G C, FlightFrameStage I 0 R H G C := by
  let F := fun t x => flightFrameCone (H t x)
  have hD : FlightFrameMatrix I 1 (fun t l => Complex.I • R t l false -
      flightFrameFrequencyOp (F t) l) 0 0 := by
    refine (((hR false).scale hI Complex.I).sub (flight_frame_frequency_op hI hF) hI).congr
      (fun _ _ _ _ => rfl) ?_ ?_
    · intro t _ x k _
      simp [flightFramePlaneDirect,smul_smul,← mul_assoc]
    intro k _
    simp [flightFramePlaneDirect,smul_smul,← mul_assoc]
  have hC : FlightFrameMatrix I 1 (fun t l => R t l true) 0 0 := hR true
  obtain ⟨G,hG⟩ := hD.tail
  obtain ⟨C,hC'⟩ := hC.tail
  rw [sub_self] at hG hC'
  refine ⟨G,C,hHam,hR,hG,?_⟩
  simpa only [Nat.cast_zero,neg_zero] using hC'

end QG.Scalar.Fields
