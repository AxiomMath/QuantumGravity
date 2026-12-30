import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSumRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBasis

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry Set MeasureTheory

set_option autoImplicit false

local notation "Poly" => MvPolynomial Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h
variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {b : ℝ} {n : ℕ}

theorem FlightFrameTimeRate.basis (hq : ∀ x, q x ∈ K) (hb : 0 < b) (hl : ∀ x, 1 ≤ l x)
    (y p : Ξ → ℝ → Space3) (Z : Ξ → ℝ → FourierLp →L[ℂ] ℂ)
    (h : ∀ P : Poly, FlightFrameTimeRate K q l b n (fun x s =>
      Z x s (flightFrameTimeCarrier (l x) (y x s) (p x s) P)))
    {N : ℕ} {A : ℝ} (hA : 0 ≤ A) (P : Ξ → Poly) (hP : ∀ x, (P x).totalDegree ≤ N)
    (hC : ∀ x i, ‖coeff i (P x)‖ ≤ A) :
    FlightFrameTimeRate K q l b n (fun x s =>
      Z x s (flightFrameTimeCarrier (l x) (y x s) (p x s) (P x))) := by
  obtain ⟨S, hS⟩ := flight_frame_time_basis N
  let w (i : Axis →₀ ℕ) (x : Ξ) (s : ℝ) : ℂ :=
    coeff i (P x) * Z x s
      (flightFrameTimeCarrier (l x) (y x s) (p x s) (MvPolynomial.monomial i (1 : ℂ)))
  have hTerm (i : Axis →₀ ℕ) : FlightFrameTimeRate K q l b n (w i) :=
    (h (MvPolynomial.monomial i 1)).bounded_mul hl hA (fun x => hC x i)
  have hRead (x : Ξ) (s : ℝ) :
      Z x s (flightFrameTimeCarrier (l x) (y x s) (p x s) (P x)) = ∑ i ∈ S, w i x s := by
    rw [hS (P x) (hP x) (zero_lt_one.trans_le (hl x)) (y x s) (p x s)]
    simp only [w, map_sum, map_smul, smul_eq_mul]
  simp_rw [hRead]
  exact FlightFrameTimeRate.sum S w (fun i _ => hTerm i) hq hb

end QG.Scalar.Fields
