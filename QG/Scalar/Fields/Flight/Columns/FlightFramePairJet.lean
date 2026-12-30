import QG.Scalar.Fields.Flight.Columns.FlightFrameDegree
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlatComposition

/-! The ordered scalar composition terms. The sum over coordinate
words includes multiplicities, hence the Taylor factorial in the
momentum jet. No angular derivative is paid at degree zero. -/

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

def flightFramePairJet (f : E → Function3) (a : Space3 → ℂ)
    (g : E → Function3) (b : Space3 → ℂ) (j : ℕ) (v : Fin j → Axis)
    (t : E) (x k : Space3) : ℂ :=
  ((f t x * spatialDerivative (g t) (List.ofFn v) x : ℝ) : ℂ) *
    (flightFrameMomentumJet a j v k * b k)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem flight_frame_pair_zero (f : E → Function3) (a : Space3 → ℂ)
    (g : E → Function3) (b : Space3 → ℂ) (v : Fin 0 → Axis) (t : E) (x k : Space3) :
    flightFramePairJet f a g b 0 v t x k =
      ((f t x:ℂ) * a k) * ((g t x:ℂ) * b k) := by
  simp [flightFramePairJet,flightFrameMomentumJet,spatialDerivative]
  ring

theorem flight_frame_pair_degree (hI : IsOpen I) (hf : FlightFrameAtInfinity I f c)
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (hda : FlightFrameHomogeneous d a)
    (hg : FlightFrameAtInfinity I g r) (hb : ContDiffOn ℝ ∞ b {0}ᶜ)
    (hdb : FlightFrameHomogeneous e b) (j : ℕ) (v : Fin j → Axis) :
    FlightFrameDegree I (d+e-j) (flightFramePairJet f a g b j v)
      (fun k => if j = 0 then ((c:ℂ)*a k) * ((r:ℂ)*b k) else 0) := by
  have hjet := hda.momentumJet ha j v
  have hmul := (FlightFrameDegree.momentum (I := I) (flight_frame_jet_smooth ha j v) hjet).mul
    (FlightFrameDegree.momentum hb hdb)
  have hpos := hf.mul (hg.word hI (List.ofFn v))
  have h := FlightFrameDegree.single hpos ((flight_frame_jet_smooth ha j v).mul hb) hmul.flat
  rw [show d-(j:ℝ)+e = d+e-j by ring] at h
  refine h.congr (fun _ _ _ _ _ => rfl) ?_
  intro k hk
  cases j with
  | zero =>
    simp [flightFrameMomentumJet]
    ring
  | succ j => simp [List.ofFn_succ]

end QG.Scalar.Fields
