import QG.Scalar.Fields.Flight.Corrections.FlightFrameStage
import QG.Scalar.Fields.Flight.Corrections.FlightFrameDirectUnit
import QG.Scalar.Fields.Flight.Corrections.FlightFrameDeltaPrincipal
import QG.Scalar.Fields.Flight.Corrections.FlightFrameReflectedNext
import QG.Scalar.Fields.Flight.Corrections.FlightFrameDirectNext

/-! The commutator raises the reflected order and leaves the
first direct correction fixed, including at the first step. -/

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

variable {G : E → Space3 → Space3 → Mat}

theorem FlightFrameStage.next (h : FlightFrameStage I n R H G C)
    (hI : IsOpen I) (hr : ∀ t ∈ I, ∀ x, 0 < flightFrameInverseSpeed (H t x))
    (hC : ∀ t ∈ I, ∀ x k, k ≠ 0 → Mask k * C t x k * Mask k = C t x k)
    (hZ : ∀ t ∈ I, ∀ s, S * Z t s * S = Z t s)
    (hP : FlightFrameSplit I (-((n+1:ℕ):ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • (P t - flightFrameUnit))
      (fun t x => flightFramePlaneAnti (H t x) (C t x)) 0)
    (hD : FlightFrameSplit I (-((n+1:ℕ):ℝ))
      (fun t l => (l:ℂ)^(2*(n+1)) • Z t) W 0)
    (hNew : ∀ t ∈ I, ∀ l, 2 ≤ l →
      FlightFrameHamiltonian (flightFrameMove (P t) (Z t) (R t l) l)) :
    ∃ D, FlightFrameStage I (n+1) (fun t l => flightFrameMove (P t) (Z t) (R t l) l)
      H G D := by
  obtain ⟨hHam,hR,hG,hA⟩ := h
  have hDelta := flight_frame_delta_principal hI hr hC hZ hHam hR hP hD
  let B := fun t l => flightFrameMove (P t) (Z t) (R t l) l
  obtain ⟨D,hB⟩ := flight_frame_reflected_next (A := fun t l => R t l true)
    (B := fun t l => B t l true) hI hA (hDelta true)
  obtain ⟨h₀,h₁⟩ := flight_frame_unit_split hI (Nat.succ_pos n) hP hD
  refine ⟨D,hNew,hR.keep_direct h₀ h₁ hI,?_,hB⟩
  exact flight_frame_direct_next (n := n) (A := fun t l => R t l false)
    (B := fun t l => B t l false) hI hG (hDelta false)

end QG.Scalar.Fields
