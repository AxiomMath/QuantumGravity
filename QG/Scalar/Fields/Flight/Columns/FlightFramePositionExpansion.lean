import QG.Scalar.Fields.Flight.Columns.FlightFrameBandExpansion

/-! Multiplication by an uncut coefficient on the left. -/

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

theorem flight_frame_identity_expansion (hI : IsOpen I) :
    FlightFrameExpansion I 0 (fun _ _ => ContinuousLinearMap.id ℂ FourierLp)
      (flightFrameLeading (fun _ _ => (1 : Space3 → ℂ))) 1 := by
  have hA : flightFrameMomentumOp (fun _ => 1) = ContinuousLinearMap.id ℂ FourierLp := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    simpa only [one_mul,ContinuousLinearMap.id_apply] using
      (flight_frame_momentum_op (measurable_const : Measurable (fun _ : Space3 => (1:ℂ)))
        (fun _ => le_rfl)).2 u
  have h : FlightFrameBandMultiplier (fun _ => 1) (flightFrameWindow*1) 0 := by
    rw [mul_one]
    exact flight_frame_band_identity
  have hd : FlightFrameHomogeneous 0 1 := fun r _ k _ => by rw [Real.rpow_zero,one_smul]; rfl
  have ha : ContDiffOn ℝ ∞ (1:Space3 → ℂ) {0}ᶜ := contDiffOn_const
  simpa only [hA,Nat.mul_zero,pow_zero,one_smul] using h.expansion ha hd hI

theorem FlightFrameAtInfinity.expansion {p : E → Function3} {c : ℝ}
    (h : FlightFrameAtInfinity I p c) (hI : IsOpen I) :
    FlightFrameExpansion I 0 (fun t _ => flightFramePositionOp (fun x => (p t x : ℂ)))
      (flightFrameLeading (fun t x _ => (p t x : ℂ))) (fun _ => (c:ℂ)) := by
  apply (FlightFrameDegree.position h).expansion hI
  · intro K hK hKI
    obtain ⟨C,hC,hM⟩ := h.multiplier hI hK hKI
    exact .of_bound hC fun t ht _ _ => (hM t ht).2.2.2
  intro K hK hKI m
  let A := fun (t : E) (_ : ℝ) => flightFramePositionOp (fun x => (p t x : ℂ))
  let idOp := ContinuousLinearMap.id ℂ FourierLp
  obtain ⟨C,hC,hM⟩ := h.multiplier hI hK hKI
  have hId := (flight_frame_identity_expansion hI).price K hK hKI (m+1)
  have hprice : FlightFrameApproximation K m (fun _ _ => idOp)
      (fun _ => W (fun _ _ => 1)) := by
    refine (hId.mono (by omega : m ≤ 2*(m+1))).trans ?_
    exact .of_eq fun t _ l _ => flight_frame_leading_succ (fun _ _ _ => 1) m t l
  refine (FlightFrameApproximation.of_eq ?_).trans
    ((hprice.post (D := A) hC (fun t ht _ _ => (hM t ht).2.2.2)).trans (.of_eq ?_))
  · exact fun _ _ _ _ => (ContinuousLinearMap.comp_id _).symm
  intro t ht l hl
  have hs : ContDiffOn ℝ ∞ (fun _ : Space3 => (1:ℂ)) {0}ᶜ := contDiffOn_const
  have he := flight_frame_window_single hI h hs (hKI ht) l
  simp only [mul_one] at he
  rw [flight_frame_window_momentum hs,he]

end QG.Scalar.Fields
