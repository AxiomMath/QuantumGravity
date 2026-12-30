import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximationProduct
import QG.Scalar.Fields.Flight.Columns.FlightFramePairTerm
import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftProduct

/-! Ordered product of two separated raw entries at every integer
precision. The only scaling parameter is s = l⁻². -/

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

variable {f g : E → Function3} {c r : ℝ}

local notation "M" => flightFrameMomentumOp
local notation "P" => flightFramePositionOp
local notation "W" => flightFrameWindowOp

theorem flight_frame_pair_product (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hf : FlightFrameAtInfinity I f c) (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hg : FlightFrameAtInfinity I g r) (hb : ContDiffOn ℝ ∞ b {0}ᶜ) (N : ℕ) :
    FlightFrameApproximation K (2*(N+1))
      (fun t l => W (fun x k => (f t x:ℂ)*a k) l ∘L W (fun x k => (g t x:ℂ)*b k) l)
      (fun t l => ∑ j ∈ Finset.range (N+1), ∑ v : Fin j → Axis,
        ((l:ℂ)⁻¹)^(2*j) • W (flightFramePairJet f a g b j v t) l) := by
  let s (l : ℝ) := (l^2)⁻¹
  let U (l : ℝ) := M (fun k => (flightFrameWindow*a) (s l • k))
  let V (l : ℝ) := M (fun k => (flightFrameWindow*b) (s l • k))
  let X (t : E) := P (fun x => (f t x:ℂ))
  let Y (t : E) := P (fun x => (g t x:ℂ))
  let T (t : E) (l : ℝ) := flightFrameOperatorComposition (flightFrameWindow*a) (g t) N (s l)
  obtain ⟨ha',hac⟩ := flight_frame_window_smooth ha
  obtain ⟨hb',hbc⟩ := flight_frame_window_smooth hb
  obtain ⟨C,hC,h⟩ := hg.composition hI hK hKI ha' hac N
  have h₀ : FlightFrameApproximation K (2*(N+1)) (fun t l => U l ∘L Y t) T := by
    refine .of_op hC fun t ht l _ => ?_
    simpa only [T,U,Y,s,← inv_pow,← pow_mul] using h t ht (s l) (by dsimp only [s]; positivity)
  obtain ⟨D,hD,hX⟩ := hf.multiplier hI hK hKI
  have h₁ := (h₀.pre hI hK hKI (FlightFrameLeftForm.momentum hb' hbc)).post
    (D := fun t _ => X t) hD (fun t ht _ _ => (hX t ht).2.2.2)
  have h₂ := FlightFrameApproximation.sum (Finset.range (N+1)) fun j _ =>
    FlightFrameApproximation.sum Finset.univ fun v _ =>
      (flight_frame_pair_term hI hK hKI hf ha hg hb j v (2*(N+1))).scale
        (d := fun l => ((l:ℂ)⁻¹)^(2*j)) (flight_frame_inv_weight (2*j))
  refine (FlightFrameApproximation.of_eq ?_).trans (h₁.trans
    ((FlightFrameApproximation.of_eq ?_).trans h₂))
  · intro t ht l _
    rw [flight_frame_window_single hI hf ha (hKI ht),flight_frame_window_single hI hg hb (hKI ht)]
    rfl
  intro t ht l _
  simp only [T,flightFrameOperatorComposition,ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_finsetSum,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    s,Complex.ofReal_inv,Complex.ofReal_pow,inv_pow,pow_mul,X]

end QG.Scalar.Fields
