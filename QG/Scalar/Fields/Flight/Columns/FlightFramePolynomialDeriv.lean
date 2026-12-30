import QG.Scalar.Fields.Flight.Columns.FlightFrameDegreeJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowDeriv
import QG.Scalar.Fields.Flight.Columns.FlightFramePolynomial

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

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {d : ℝ}

theorem flight_frame_polynomial_deriv
    {U : ℕ → E × ℝ → Symbol} {a : ℕ → Space3 → ℂ}
    (hU : ∀ j : ℕ, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (d-j) (U j) (a j))
    (hI : IsOpen I) {t : E} (ht : t ∈ I) (n : ℕ) (l s : ℝ) :
    let D := fun j (q : E × ℝ) x k => fderiv ℝ (fun z => U j z x k) q (0,1)
    HasDerivAt (fun v : ℝ => flightFramePolynomial U n (t,v) l)
      (flightFramePolynomial D n (t,s) l) s := by
  dsimp only
  unfold flightFramePolynomial
  have hLine : HasDerivAt (fun v : ℝ => (t, v)) (0, 1) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id' s)
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hWindow := (hU j).sep.window_deriv (hI.prod isOpen_univ)
    (t := (t, s)) ⟨ht, mem_univ s⟩ ((0, 1) : E × ℝ) l
  have hTerm := (hWindow.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hLine
  exact (hTerm.congr_deriv hWindow.2).const_smul (((l : ℂ)⁻¹) ^ (2 * j))

end QG.Scalar.Fields
