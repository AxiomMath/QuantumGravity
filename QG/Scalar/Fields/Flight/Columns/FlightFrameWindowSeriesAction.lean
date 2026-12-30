import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowOp
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowSeries

/-! Match both translated entries of the generator with the
angular Fourier operators. The same cutoff occurs at every
degree and in the principal term. -/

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

local notation "Phase" => Space3 × Space3

variable {m : ℕ}

def flightFrameWindowAt (H : Symbol) (z w : Phase) : ℂ :=
  flightFrameWindow (z.2+w.2) * H (z.1+w.1) (z.2+w.2)

def flightFrameWindowSeriesOp (l : ℝ) (H : Fin (m+1) → Symbol) : Op :=
  ∑ j, ((l:ℂ)⁻¹)^(2*j.val) • flightFrameWindowOp (H j) l

theorem FlightFrameSeparable.window_at (h : FlightFrameSeparable I F a)
    (hI : IsOpen I) {t : E} (ht : t ∈ I) (l : ℝ) (y p : Space3) :
    FlightFrameLeftAction (fun x k =>
      flightFrameWindowAt (F t) (y,p) (x-y,(l^2)⁻¹ • k-p)) (flightFrameWindowOp (F t) l) := by
  have hx (a b : Space3) : a+(b-a) = b := by rw [add_comm,sub_add_cancel]
  simp only [flightFrameWindowAt,hx]
  exact h.action hI ht l

theorem flight_frame_window_series_action
    {H : Fin (m+1) → E → Symbol} {b : Fin (m+1) → Space3 → ℂ}
    (h : ∀ j, FlightFrameSeparable I (H j) (b j))
    (hI : IsOpen I) {t : E} (ht : t ∈ I) (l : ℝ) (y p : Space3) :
    FlightFrameLeftAction (fun x k =>
      flightFrameWindowSeries l (fun j => H j t) (y,p) (x-y,(l^2)⁻¹ • k-p))
      (flightFrameWindowSeriesOp l (fun j => H j t)) := by
  let A (j : Fin (m+1)) := fun x k => flightFrameWindowAt (H j t) (y,p)
    (x-y,(l^2)⁻¹ • k-p)
  have he : (fun x k =>
      flightFrameWindowSeries l (fun j => H j t) (y,p) (x-y,(l^2)⁻¹ • k-p)) =
      ∑ j : Fin (m+1), ((l:ℂ)⁻¹)^(2*j.val) • A j := by
    funext x k
    simp only [Finset.sum_apply,Pi.smul_apply,A,flightFrameWindowAt,flightFrameWindowSeries,
      ← Complex.ofReal_inv,← Complex.ofReal_pow,Complex.coe_smul]
  rw [he]
  exact FlightFrameLeftAction.sum Finset.univ fun j _ =>
    ((h j).window_at hI ht l y p).scale _

end QG.Scalar.Fields
