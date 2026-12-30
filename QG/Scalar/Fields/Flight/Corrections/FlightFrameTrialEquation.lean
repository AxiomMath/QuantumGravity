import QG.Scalar.Fields.Flight.Columns.FlightFramePolynomialDeriv
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionExpansion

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

theorem flight_frame_trial_deriv
    {U D : ℕ → E × ℝ → Symbol} {a : ℕ → Space3 → ℂ}
    (hU : ∀ j : ℕ, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (d-j) (U j) (a j))
    (hD : ∀ j, ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => U j (t,r) x k) (D j (t,s) x k) s)
    (hI : IsOpen I) {t : E} (ht : t ∈ I) (n : ℕ) (l s : ℝ) :
    HasDerivAt (fun v : ℝ => flightFramePolynomial U n (t,v) l)
      (flightFramePolynomial D n (t,s) l) s := by
  let D₀ (j : ℕ) (q : E × ℝ) (x k : Space3) :=
    fderiv ℝ (fun z => U j z x k) q (0, 1)
  have hPolynomial : HasDerivAt (fun v : ℝ => flightFramePolynomial U n (t,v) l)
      (flightFramePolynomial D₀ n (t,s) l) s :=
    flight_frame_polynomial_deriv hU hI ht n l s
  refine hPolynomial.congr_deriv ?_
  unfold flightFramePolynomial
  refine Finset.sum_congr rfl fun j _ => congrArg (((l : ℂ)⁻¹) ^ (2 * j) • ·) ?_
  apply flight_frame_window_congr
  intro x k hk
  have hEmbedding : ContDiff ℝ ∞ (fun q : E × ℝ => (q, x, k)) :=
    contDiff_id.prodMk contDiff_const
  have hSlice : ContDiffOn ℝ ∞ (fun q : E × ℝ => U j q x k) (I ×ˢ univ) :=
    (hU j).sep.smooth.1.comp hEmbedding.contDiffOn
      (fun q hq => ⟨hq, mem_univ x, hk⟩)
  have hMem : (t, s) ∈ I ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ s⟩
  have hLocal := hSlice.contDiffAt ((hI.prod isOpen_univ).mem_nhds hMem)
  have hLine : HasDerivAt (fun v : ℝ => (t, v)) (0, 1) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id' s)
  have hPoint := (hLocal.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hLine
  exact hPoint.unique (hD j t ht x k hk s)

theorem flight_frame_trial_initial
    {U : ℕ → E × ℝ → Symbol} (hI : IsOpen I) {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I)
    {P : Prop} [Decidable P]
    (hU : ∀ j : ℕ, ∀ t ∈ I, ∀ x k, k ≠ 0 →
      U j (t,0) x k = if j = 0 then (if P then 1 else 0) else 0) (n : ℕ) :
    FlightFrameApproximation K (2*n)
      (fun _ _ => if P then ContinuousLinearMap.id ℂ FourierLp else 0)
      (fun t => flightFramePolynomial U n (t,0)) := by
  let H : ℕ → E → Symbol := flightFrameLeading (fun _ _ => if P then (1 : Space3 → ℂ) else 0)
  have hReplace : FlightFrameApproximation K (2*n)
      (flightFramePolynomial H n) (fun t => flightFramePolynomial U n (t,0)) := by
    apply FlightFrameApproximation.of_eq
    intro t ht l _
    unfold flightFramePolynomial
    refine Finset.sum_congr rfl fun j _ => congrArg (((l : ℂ)⁻¹) ^ (2 * j) • ·) ?_
    apply flight_frame_window_congr
    intro x k hk
    rw [hU j t (hKI ht) x k hk]
    by_cases hj : j = 0 <;> by_cases hP : P <;> simp [H, flightFrameLeading, hj, hP]
  refine (show FlightFrameApproximation K (2*n)
      (fun _ _ => if P then ContinuousLinearMap.id ℂ FourierLp else 0)
      (flightFramePolynomial H n) from ?_).trans hReplace
  by_cases hP : P
  · simpa only [H, ite_eq_left hP] using (flight_frame_identity_expansion hI).price K hK hKI n
  · apply FlightFrameApproximation.of_eq
    intro t _ l _
    simp only [ite_eq_right hP, flightFramePolynomial]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hZero : H j t = 0 := by
      by_cases hj : j = 0
      · simp [H, flightFrameLeading, hj, hP]
        rfl
      · simp [H, flightFrameLeading, hj]
    rw [hZero, flight_frame_window_zero]
    exact smul_zero (A := Op) (((l : ℂ)⁻¹) ^ (2 * j))

end QG.Scalar.Fields
