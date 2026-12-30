import QG.Scalar.Fields.Flight.Columns.FlightFramePairJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierGerm

/-! For the inner momentum cutoff the exterior error is rapid.
In the interior every derivative on the outer cutoff drops out. -/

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

theorem flight_frame_pair_term (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hf : FlightFrameAtInfinity I f c) (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    (hg : FlightFrameAtInfinity I g r) (hb : ContDiffOn ℝ ∞ b {0}ᶜ)
    (j : ℕ) (v : Fin j → Axis) (m : ℕ) :
    FlightFrameApproximation K m
      (fun t l => P (fun x => (f t x:ℂ)) ∘L
        ((P (fun x => (spatialDerivative (g t) (List.ofFn v) x:ℂ)) ∘L
          M (fun k => flightFrameMomentumJet (flightFrameWindow*a) j v ((l^2)⁻¹ • k))) ∘L
          M (fun k => (flightFrameWindow*b) ((l^2)⁻¹ • k))))
      (fun t => W (flightFramePairJet f a g b j v t)) := by
  let u := flightFrameMomentumJet (flightFrameWindow*a) j v
  let w := flightFrameMomentumJet a j v * b
  obtain ⟨ha',hac⟩ := flight_frame_window_smooth ha
  obtain ⟨hb',hbc⟩ := flight_frame_window_smooth hb
  obtain ⟨hu,huc⟩ := flight_frame_momentum_jet ha' hac j v
  have hw : ContDiffOn ℝ ∞ w {0}ᶜ := (flight_frame_jet_smooth ha j v).mul hb
  obtain ⟨hw',hwc⟩ := flight_frame_window_smooth hw
  have he (k : Space3) (hk : ‖k‖ ∈ Ioo (1/4:ℝ) 4) :
      (u * (flightFrameWindow*b)) k = (flightFrameWindow*w) k := by
    simp only [u,w,Pi.mul_apply,flight_frame_window_jet a j v hk,mul_left_comm _ (flightFrameWindow k)]
  have hdiff := flight_frame_multiplier_germ K (hu.mul hb') huc.mul_right hw' hwc he m
  let D := fun t => spatialDerivative (g t) (List.ofFn v)
  let q := fun t x => f t x * D t x
  have hD := hg.word hI (List.ofFn v)
  have hq := hf.mul hD
  obtain ⟨C,hC,hP⟩ := hq.multiplier hI hK hKI
  have h := hdiff.post (D := fun t _ => P (fun x => (q t x:ℂ))) hC
    (fun t ht _ _ => (hP t ht).2.2.2)
  refine FlightFrameApproximation.trans (.of_eq ?_) (h.trans (.of_eq ?_))
  · intro t ht l _
    obtain ⟨_,_,hF⟩ := hf.multiplier hI hK hKI
    obtain ⟨_,_,hG⟩ := hD.multiplier hI hK hKI
    obtain ⟨_,_,hU⟩ := flight_frame_scaled_multiplier hu huc
    obtain ⟨_,_,hV⟩ := flight_frame_scaled_multiplier hb' hbc
    obtain ⟨_,hm,hB,_⟩ := hF t ht
    obtain ⟨_,hn,hC',_⟩ := hG t ht
    obtain ⟨hx,hy,_⟩ := hU (l^2)⁻¹
    obtain ⟨hx',hy',_⟩ := hV (l^2)⁻¹
    rw [ContinuousLinearMap.comp_assoc,flight_frame_momentum_mul hx hy hx' hy',
      ← ContinuousLinearMap.comp_assoc,flight_frame_position_mul hm hB hn hC']
    simp only [q,D,Complex.ofReal_mul]
    rfl
  intro t ht l _
  exact (flight_frame_window_single hI hq hw (hKI ht) l).symm

end QG.Scalar.Fields
