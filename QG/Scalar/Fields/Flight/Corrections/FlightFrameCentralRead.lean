import QG.Scalar.Fields.Flight.Corrections.FlightFrameCentralMove
import QG.Scalar.Fields.Flight.Corrections.FlightFrameDiagonal
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSector
import QG.Scalar.Fields.Flight.Columns.FlightFrameLeadingExpansion

/-! Recover the central entry from the principal of the actual
operator on arbitrary translated carriers. -/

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {A B : E → ℝ → Block} {F : E → Space3 → Space3 → Mat} {a : Space3 → Mat}

theorem FlightFrameCentral.read (h : FlightFrameCentral I A) (hI : IsOpen I)
    (g : FlightFrameMatrix I 0 A F a) :
    ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ j, j ≠ sc → F t x k sc j = 0 := by
  intro t ht x k hk j hj
  obtain ⟨U,hU,h₀⟩ := (g sc j).sub (h j hj) hI
  have hz := hU.unique_zero hI (by decide : 0 < 1) isCompact_singleton
    (singleton_subset_iff.mpr ht)
    (.of_eq fun _ _ _ _ => sub_self _) (mem_singleton t) x k hk
  rw [h₀ t ht x k hk] at hz
  exact sub_eq_zero.mp hz

theorem flight_frame_central_read {P Z : E → Split} {R : E → ℝ → Split}
    {F : E → Space3 → Space3 → ℂ} {G : E → Space3 → Space3 → Mat}
    (hI : IsOpen I)
    (hP : ∀ s, ∃ F a, FlightFrameMatrix I 0 (fun t _ => P t s) F a)
    (hp : ∀ t ∈ I, ∀ s j, j ≠ sc → P t s sc j = 0)
    (hz : ∀ t ∈ I, ∀ s j, j ≠ sc → Z t s sc j = 0)
    (hR : ∀ s, FlightFrameCentral I (fun t l => (l:ℂ)^2 • R t l s))
    (hG : FlightFrameMatrix I 0 (fun t l => (l:ℂ)^2 •
      (Complex.I • flightFrameMove (P t) (Z t) (R t l) l false -
        flightFrameFrequencyOp (F t) l)) G 0) :
    ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ j, j ≠ sc → G t x k sc j = 0 := by
  have h := (flight_frame_central_move hI hP hp hz hR false).scale hI Complex.I
  refine FlightFrameCentral.read ?_ hI hG
  refine h.congr ?_
  intro t _ l _ j hj
  have hf : flightFrameFrequencyOp (F t) l sc j = 0 := by
    rw [flightFrameFrequencyOp,Matrix.mul_diagonal,(flight_frame_screen_sector hj).1,zero_mul]
  simp only [Matrix.smul_apply,Matrix.sub_apply,hf,sub_zero]
  exact smul_comm _ _ _

end QG.Scalar.Fields
