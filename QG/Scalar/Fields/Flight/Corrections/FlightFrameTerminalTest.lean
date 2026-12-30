import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealTest
import QG.Scalar.Fields.Flight.Corrections.FlightFrameMoveDelta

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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {X : E → ℝ → (Slots) → Slots} {n m : ℕ}

theorem flight_frame_terminal_test (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (h : ∀ j, FlightFrameTestBound K n (fun t l u => X t l u j)) (i : Component) :
    FlightFrameTestBound K n (fun t l u =>
      ((-Complex.I * ((l:ℂ)⁻¹)^2) • flightFrameAct S (X t l u)) i) := by
  have hUnit (s : Bool) :
      ∃ F a, FlightFrameMatrix I 0 (fun _ _ => flightFrameUnit s) F a := by
    cases s with
    | false => exact ⟨_,_,flight_frame_screen_matrix hI⟩
    | true => exact ⟨0,0,FlightFrameMatrix.zero hI⟩
  have hZero (u : Slots) : flightFrameAct (0 : Block) u = 0 := by
    funext j
    simp [flightFrameAct]
  have hScreen : FlightFrameTestBound K n (fun t l u => flightFrameAct S (X t l u) i) := by
    have hTest := flight_frame_real_test (P := fun _ => flightFrameUnit) hK hKI hUnit h i
    simpa only [flightFrameRealAct, flightFrameUnit, Bool.false_eq_true, ite_false, ite_true,
      hZero, add_zero] using hTest
  obtain ⟨N,C,hC,hTest⟩ := hScreen
  refine ⟨N,C,hC,?_⟩
  intro t ht l hl p hp hp' u M hM hu
  have hl₁ : 1 ≤ l := le_trans (by norm_num) hl
  have hl₀ : 0 ≤ l := zero_le_one.trans hl₁
  have hFactor : ‖-Complex.I * ((l:ℂ)⁻¹)^2‖ ≤ 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hl₀]
    exact pow_le_one₀ (inv_nonneg.mpr hl₀) (inv_le_one_of_one_le₀ hl₁)
  change ‖((-Complex.I * ((l:ℂ)⁻¹)^2) • flightFrameAct S (X t l u)) i‖ ≤ _
  rw [Pi.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hFactor).trans (hTest t ht hl p hp hp' hM hu)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem FlightFrameTestBound.lower {Y : E → ℝ → (Slots) → FourierLp}
    (h : FlightFrameTestBound K n Y) (hm : m ≤ n) :
    FlightFrameTestBound K m Y := by
  obtain ⟨N,C,hC,hBound⟩ := h
  refine ⟨N,C,hC,?_⟩
  intro t ht l hl p hp hp' u M hM hu
  have hl₁ : 1 ≤ l := le_trans (by norm_num) hl
  exact (hBound t ht hl p hp hp' hM hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hl₁)) (inv_le_one_of_one_le₀ hl₁) hm)
    (mul_nonneg hC hM))

end QG.Scalar.Fields
