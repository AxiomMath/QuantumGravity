import QG.ScalarModel.Shares
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The ordered second moment of the pulse phase derivative. -/

noncomputable section

open MeasureTheory hiding integral_add integral_sub integral_const_mul
open intervalIntegral
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The phase and area cancellations determine the triangular integral of the
time-weighted pulse. -/
theorem stationPulseTriangle {σ : ℝ} (h : ℝ → ℝ) (hc : Continuous h)
    (f : ℝ → ℂ) (hd : ∀ t, HasDerivAt f (2*Complex.I*(h t:ℂ)*f t) t)
    (hn : ∀ t, f t * conj (f t) = 1) (hl : f (-σ) = 1) (hr : f σ = -1)
    (hf : (∫ t in -σ..σ, f t) = 0)
    (ha : (∫ t in -σ..σ, ∫ u in -σ..t, f t * conj (f u)).im = 0) :
    let g := fun (t : ℝ) => (t:ℂ)*(h t:ℂ)*f t
    4 * (∫ t in -σ..σ, ∫ u in -σ..t, g t * conj (g u)) =
      2 * Complex.I * (∫ t in -σ..σ, (t:ℂ)^2*(h t:ℂ)) := by
  intro g
  let F (t : ℝ) := ∫ u in -σ..t, f u
  let C (t : ℝ) := F t - (σ : ℂ)
  let K (t : ℝ) := (t : ℂ) * f t - C t
  let d (t : ℝ) := 2 * Complex.I * g t
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have cfConj : Continuous (fun t => conj (f t)) := Complex.continuous_conj.comp cf
  have cId : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
  have cd : Continuous d := by
    dsimp only [d, g]
    exact continuous_const.mul ((cId.mul (Complex.continuous_ofReal.comp hc)).mul cf)
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    integral_hasDerivAt_right (cf.intervalIntegrable (-σ) t)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hFConj (t : ℝ) : HasDerivAt (fun u => conj (F u)) (conj (f t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hF t)
  have hC (t : ℝ) : HasDerivAt C (f t) t := (hF t).sub_const _
  have hCConj (t : ℝ) : HasDerivAt (fun u => conj (C u)) (conj (f t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hC t)
  have hK (t : ℝ) : HasDerivAt K (d t) t := by
    have hId : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
      change HasDerivAt (fun u : ℝ => (u : ℂ)) (Complex.ofRealCLM 1) t
      exact Complex.ofRealCLM.hasDerivAt
    convert ((hId.mul (hd t)).sub (hC t)) using 1
    dsimp only [d, g]
    ring
  have hFl : F (-σ) = 0 := integral_same
  have hFr : F σ = 0 := hf
  have hKl : K (-σ) = 0 := by simp [K, C, hFl, hl]
  have hKr : K σ = 0 := by simp [K, C, hFr, hr]

  -- The area condition kills the imaginary part. The product rule kills the real part.
  let A := ∫ t in -σ..σ, f t * conj (F t)
  have hAim : A.im = 0 := by
    simpa only [A, F, integral_const_mul, intervalIntegral_conj] using ha
  have hAreaConj : (∫ t in -σ..σ, F t * conj (f t)) = conj A := calc
    _ = ∫ t in -σ..σ, conj (f t * conj (F t)) := by
      apply integral_congr
      intro t _
      simp [mul_comm]
    _ = _ := intervalIntegral_conj
  have hAreaSum : A + conj A = 0 := by
    have hp := integral_deriv_mul_eq_sub_of_hasDerivWithinAt
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => (hFConj t).hasDerivWithinAt)
      (cf.intervalIntegrable (-σ) σ) (cfConj.intervalIntegrable (-σ) σ)
    have hi : IntervalIntegrable (fun t => f t * conj (F t)) volume (-σ) σ :=
      (cf.mul (Complex.continuous_conj.comp cF)).intervalIntegrable _ _
    have hj : IntervalIntegrable (fun t => F t * conj (f t)) volume (-σ) σ :=
      (cF.mul cfConj).intervalIntegrable _ _
    rw [integral_add hi hj, hAreaConj, hFl, hFr] at hp
    simpa only [A, zero_mul, sub_zero] using hp
  have hArea : A = 0 := by
    apply Complex.ext
    · have hre := congrArg Complex.re hAreaSum
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
      simp only [Complex.zero_re]
      linarith
    · simpa only [Complex.zero_im] using hAim

  have hFirstMoment : (∫ t in -σ..σ, (t : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_id, neg_sq, sub_self, zero_div, Complex.ofReal_zero]
  have hConjInt : (∫ t in -σ..σ, conj (f t)) = 0 := by
    rw [intervalIntegral_conj, hf, map_zero]
  have hKernel : (∫ t in -σ..σ, K t * conj (f t)) = 0 := calc
    _ = ∫ t in -σ..σ, (t : ℂ) - (F t * conj (f t) - (σ : ℂ) * conj (f t)) := by
      apply integral_congr
      intro t _
      change ((t : ℂ) * f t - (F t - (σ : ℂ))) * conj (f t) = _
      rw [sub_mul, sub_mul, mul_assoc, hn, mul_one]
    _ = 0 := by
      have hi : IntervalIntegrable (fun t => F t * conj (f t)) volume (-σ) σ :=
        (cF.mul cfConj).intervalIntegrable _ _
      have hj : IntervalIntegrable (fun t => (σ : ℂ) * conj (f t)) volume (-σ) σ :=
        (continuous_const.mul cfConj).intervalIntegrable _ _
      rw [integral_sub (cId.intervalIntegrable (-σ) σ) (hi.sub hj), integral_sub hi hj,
        hAreaConj, hArea, integral_const_mul, hConjInt, hFirstMoment]
      simp
  have hMixed : (∫ t in -σ..σ, d t * conj (C t)) = 0 := by
    have hp := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun t _ => (hK t).hasDerivWithinAt) (fun t _ => (hCConj t).hasDerivWithinAt)
      (cd.intervalIntegrable (-σ) σ) (cfConj.intervalIntegrable (-σ) σ)
    rw [hKernel, hKl, hKr, zero_mul, zero_mul, sub_zero, zero_sub] at hp
    exact neg_eq_zero.mp hp.symm

  have hPrimitive (t : ℝ) : (∫ u in -σ..t, conj (d u)) = conj (K t) := by
    rw [intervalIntegral_conj, integral_eq_sub_of_hasDerivAt (fun u _ => hK u)
      (cd.intervalIntegrable _ _), hKl, sub_zero]
  have hFactor (t u : ℝ) : d t * conj (d u) = 4 * (g t * conj (g u)) := by
    simp only [d, map_mul, map_ofNat, Complex.conj_I]
    calc
      _ = ((2 : ℂ) * 2) * (Complex.I * (-Complex.I)) * (g t * conj (g u)) := by ring
      _ = _ := by norm_num [Complex.I_mul_I]
  have cq : Continuous (fun t : ℝ => (t : ℂ) * f t) := cId.mul cf
  have cC : Continuous C := cF.sub continuous_const
  calc
    _ = ∫ t in -σ..σ, ∫ u in -σ..t, d t * conj (d u) := by
      simp_rw [hFactor, integral_const_mul]
    _ = ∫ t in -σ..σ, d t * conj (K t) := by
      simp_rw [integral_const_mul, hPrimitive]
    _ = ∫ t in -σ..σ, d t * conj ((t : ℂ) * f t) - d t * conj (C t) := by
      apply integral_congr
      intro t _
      simp only [K, map_sub, mul_sub]
    _ = ∫ t in -σ..σ, d t * conj ((t : ℂ) * f t) := by
      have hi : IntervalIntegrable (fun t => d t * conj ((t : ℂ) * f t)) volume (-σ) σ :=
        (cd.mul (Complex.continuous_conj.comp cq)).intervalIntegrable _ _
      have hj : IntervalIntegrable (fun t => d t * conj (C t)) volume (-σ) σ :=
        (cd.mul (Complex.continuous_conj.comp cC)).intervalIntegrable _ _
      rw [integral_sub hi hj, hMixed, sub_zero]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr
      intro t _
      simp only [d, g, map_mul, Complex.conj_ofReal]
      calc
        _ = (2 * Complex.I) * (((t : ℂ)^2 * (h t : ℂ)) * (f t * conj (f t))) := by ring
        _ = _ := by rw [hn, mul_one]

end QG.Scalar.Measurements.Stations
