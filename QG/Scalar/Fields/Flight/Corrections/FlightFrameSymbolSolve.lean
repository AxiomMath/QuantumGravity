import QG.Scalar.Fields.Flight.Columns.FlightFrameDegreeJet
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpCoefficient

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

theorem FlightFrameDegree.solve [FiniteDimensional ℝ E]
    {R : E × ℝ → Symbol} (h : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d R 0)
    (hI : IsOpen I) {p : E → Function3} (hp : FlightFrameCoefficient I p) :
    ∃ H : E × ℝ → Symbol, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d H 0 ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → H (t,0) x k = 0 ∧
        ∀ s : ℝ, HasDerivAt (fun v : ℝ => H (t,v) x k)
          ((p t x : ℂ) * H (t,s) x k + R (t,s) x k) s := by
  let P (z : E × ℝ) (x : Space3) := Real.exp (z.2 * p z.1 x)
  let N (z : E × ℝ) (x : Space3) := Real.exp (z.2 * (-p z.1 x))
  have hpNeg : FlightFrameCoefficient I (fun t x => -p t x) :=
    (hp.scale (-1)).congr fun t _ => by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
  have hP : FlightFrameAtInfinity (I ×ˢ (univ : Set ℝ)) P 1 := hp.mul_parameter.exp
  have hN : FlightFrameAtInfinity (I ×ˢ (univ : Set ℝ)) N 1 := hpNeg.mul_parameter.exp
  have hZero : (0 : Space3 → ℂ) = fun _ => 0 := rfl
  let Q (z : E × ℝ) (x k : Space3) : ℂ := (N z x : ℂ) * R z x k
  have hQ : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d Q 0 := by
    rw [hZero]
    simpa only [Q, zero_add, Pi.zero_apply, mul_zero] using (FlightFrameDegree.position hN).mul h
  let S (z : E × ℝ) (x k : Space3) : ℂ := ∫ q in (0 : ℝ)..z.2, Q (z.1, q) x k
  have hS : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d S 0 := hQ.primitive hI
  let H (z : E × ℝ) (x k : Space3) : ℂ := (P z x : ℂ) * S z x k
  have hH : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d H 0 := by
    rw [hZero]
    simpa only [H, zero_add, Pi.zero_apply, mul_zero] using (FlightFrameDegree.position hP).mul hS
  refine ⟨H, hH, ?_⟩
  intro t ht x k hk
  refine ⟨?_, ?_⟩
  · simp only [H, S, intervalIntegral.integral_same, mul_zero]
  · intro s
    have hPath : ContDiff ℝ ∞ (fun q : ℝ => ((t, q), x, k)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    have hCont : Continuous (fun q : ℝ => Q (t, q) x k) :=
      (contDiffOn_univ.mp (hQ.sep.smooth.1.comp hPath.contDiffOn
        (fun q _ => ⟨⟨ht, mem_univ q⟩, mem_univ x, hk⟩))).continuous
    have hIntegral : HasDerivAt (fun q : ℝ => S (t, q) x k) (Q (t, s) x k) s :=
      intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable 0 s)
        (hCont.stronglyMeasurableAtFilter volume _) hCont.continuousAt
    have hExp : HasDerivAt (fun q : ℝ => (P (t, q) x : ℂ))
        ((p t x : ℂ) * (P (t, s) x : ℂ)) s := by
      have hReal : HasDerivAt (fun q : ℝ => Real.exp (q * p t x))
          (Real.exp (s * p t x) * p t x) s := by
        simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (p t x)).exp
      simpa only [P, Complex.ofReal_mul, mul_comm] using hReal.ofReal_comp
    have hFactor : (P (t, s) x : ℂ) * (N (t, s) x : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      change (↑(Real.exp (s * p t x) * Real.exp (s * (-p t x))) : ℂ) = 1
      rw [← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have hValue :
        ((p t x : ℂ) * (P (t, s) x : ℂ)) * S (t, s) x k +
          (P (t, s) x : ℂ) * Q (t, s) x k =
        (p t x : ℂ) * H (t, s) x k + R (t, s) x k := by
      change ((p t x : ℂ) * (P (t, s) x : ℂ)) * S (t, s) x k +
          (P (t, s) x : ℂ) * ((N (t, s) x : ℂ) * R (t, s) x k) =
        (p t x : ℂ) * ((P (t, s) x : ℂ) * S (t, s) x k) + R (t, s) x k
      rw [mul_assoc (p t x : ℂ), ← mul_assoc (P (t, s) x : ℂ), hFactor, one_mul]
    exact hValue ▸ hExp.mul hIntegral

end QG.Scalar.Fields
