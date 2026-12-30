import QG.Scalar.Fields.Flight.Columns.FlightFrameLeadingExpansion
import QG.Scalar.Fields.Flight.Columns.FlightFrameAngularSymbol
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandRescale

/-! High multipliers in a correction are scaled by their order
before composition. The screen uses the same statement at zero. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

theorem FlightFrameBandMultiplier.expansion {f : Space3 → ℂ} {n : ℕ}
    (h : FlightFrameBandMultiplier f (flightFrameWindow*a) n)
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (hd : FlightFrameHomogeneous d a)
    (hI : IsOpen I) :
    FlightFrameExpansion I d (fun _ l => (l:ℂ)^(2*n) • flightFrameMomentumOp f)
      (flightFrameLeading (fun _ _ => a)) a := by
  apply (FlightFrameDegree.momentum ha hd).expansion hI
  · intro K _ _
    obtain ⟨C,hC⟩ := h.2.1
    have hM := (flight_frame_momentum_op h.1 hC).1
    refine ⟨n,C,(norm_nonneg _).trans hM,?_⟩
    intro t ht l hl
    have hl₀ : 0 ≤ l := le_trans (by norm_num) hl
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hl₀,mul_comm]
    exact mul_le_mul_of_nonneg_right hM (pow_nonneg hl₀ _)
  exact fun K _ _ m => h.rescale ha K m

theorem flight_frame_screen_expansion (hI : IsOpen I) (i j : Component) :
    let a := fun k => screenCoordinate i k j
    FlightFrameExpansion I 0 (fun _ _ => flightFrameMomentumOp a)
      (flightFrameLeading (fun _ _ => a)) a := by
  intro a
  have ha : ContDiffOn ℝ ∞ a {0}ᶜ := fun k hk =>
    (contDiffAt_screenCoordinate i j hk).contDiffWithinAt
  have hd : FlightFrameHomogeneous 0 a := by
    intro r hr k hk
    rw [Real.rpow_zero,one_smul]
    exact radialMeshScreen_scale i j k hr.ne'
  have h : FlightFrameBandMultiplier a (flightFrameWindow*a) 0 := flight_frame_band_screen i j
  simpa only [Nat.mul_zero,pow_zero,one_smul] using h.expansion ha hd hI

theorem flight_frame_high_expansion (hI : IsOpen I)
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) {n : ℕ} (hn : 1 ≤ n) :
    let b := flightFrameAngularSymbol a n
    FlightFrameExpansion I (-(n:ℝ))
      (fun _ l => (l:ℂ)^(2*n) • flightFrameMomentumOp (flightFrameAngularHigh a n))
      (flightFrameLeading (fun _ _ => b)) b := by
  intro b
  have h : FlightFrameBandMultiplier (flightFrameAngularHigh a n) (flightFrameWindow*b) n :=
    flight_frame_band_high ha hn
  exact h.expansion (flight_frame_angular_symbol ha n).1 (flight_frame_angular_symbol ha n).2 hI

end QG.Scalar.Fields
