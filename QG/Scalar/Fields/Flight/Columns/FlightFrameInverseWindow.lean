import QG.Scalar.Fields.Flight.Corrections.FlightFramePrincipal
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowAdjoint
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlipStar
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandAdjoint

/-! Symmetric two-sided band truncation of one real, even
entry of the principal constraint inverse. -/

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

open scoped Topology

def flightFrameInverseWindow (f : Symbol) (l : ℝ) : Op :=
  let C := flightFrameBandCut l
  let M := W f l
  C * ((2:ℂ)⁻¹ • (M + star M)) * C

theorem FlightFrameDegree.inverse_window (h : FlightFrameDegree I d F a)
    (hI : IsOpen I) (hF : ∀ t ∈ I, ∀ x k, k ≠ 0 → conj (F t x k) = F t x k)
    (ha : ∀ k, k ≠ 0 → conj (a k) = a k) :
    FlightFramePrincipal I d (fun t => flightFrameInverseWindow (F t)) F a := by
  have hC : FlightFramePrincipal I 0 (fun _ => flightFrameBandCut)
      (fun _ _ _ => 1) (fun _ => 1) :=
    ⟨_,(flight_frame_cut_gradient hI).1,fun _ _ _ _ _ => rfl⟩
  have hM : FlightFramePrincipal I d (fun t => W (F t)) F a :=
    ⟨_,h.window hI,fun _ _ _ _ _ => rfl⟩
  have hS : FlightFramePrincipal I d (fun t l => star (W (F t) l)) F a := by
    obtain ⟨U,hU,h₀⟩ := h.window_adjoint hI
    exact ⟨U,hU.congr (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun k hk => (ha k hk).symm),
      fun t ht x k hk => (h₀ t ht x k hk).trans (hF t ht x k hk)⟩
  have hA := (hC.mul ((hM.add hS hI).scale hI (2:ℂ)⁻¹) hI).mul hC hI
  rw [zero_add,add_zero] at hA
  refine hA.congr (fun _ _ _ _ => rfl) ?_ ?_
  · intro t _ x k _
    ring
  intro k _
  simp only [Pi.mul_apply,Pi.add_apply]
  ring

theorem FlightFrameSeparable.inverse_window_real (h : FlightFrameSeparable I F a)
    (hI : IsOpen I) {t : E} (ht : t ∈ I)
    (hF : ∀ x k, k ≠ 0 → conj (F t x (-k)) = F t x k) {l : ℝ} (hl : 2 ≤ l) :
    let N := flightFrameInverseWindow (F t) l
    star N = N ∧ flightFrameFlip N = N ∧ flightFrameBandCut l * N = N := by
  intro N
  let C := flightFrameBandCut l
  let M := W (F t) l
  obtain ⟨hStar,hFlip,hCut⟩ := flight_frame_band_self hl
  have hC : star C = C := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact hStar v u
  have hCC : C * C = C := ContinuousLinearMap.ext fun u => hCut u
  have hJ : flightFrameFlip M = M := by
    apply ContinuousLinearMap.ext
    intro u
    unfold M
    rw [flight_frame_flip_apply,h.window_mate hI ht l flight_frame_J.1,
      flight_frame_J.1.2.2.1,flight_frame_window_congr hF l]
  change star (C * ((2:ℂ)⁻¹ • (M + star M)) * C) = _ ∧ _
  refine ⟨?_,?_,?_⟩
  · change _ = C * ((2:ℂ)⁻¹ • (M + star M)) * C
    have hs : star (M + star M) = M + star M :=
      (star_add M (star M)).trans ((congrArg (star M + ·) (star_star M)).trans (add_comm ..))
    simp only [star_mul,hC,star_smul,Complex.star_def,map_inv₀,map_ofNat,hs,mul_assoc]
  · unfold N flightFrameInverseWindow
    simp only [flight_frame_flip_mul,hFlip,flight_frame_flip_scale,map_inv₀,map_ofNat,
      map_add,flight_frame_flip_star,show flightFrameFlip (W (F t) l) = W (F t) l from hJ]
  change C * (C * ((2:ℂ)⁻¹ • (M + star M)) * C) = C * ((2:ℂ)⁻¹ • (M + star M)) * C
  rw [← mul_assoc,← mul_assoc C C,hCC]

end QG.Scalar.Fields
