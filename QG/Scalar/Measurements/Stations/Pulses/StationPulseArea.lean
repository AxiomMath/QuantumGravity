import QG.Scalar.Measurements.Stations.Pulses.StationPulseScale
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Ordered area and its affine and concatenation laws for an actual phase. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def stationPhaseArea (f : ℝ → ℂ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, f t * conj (∫ u in a..t, f u)).im

private theorem continuous_stationPrimitive {f : ℝ → ℂ} (hf : Continuous f) (a : ℝ) :
    Continuous fun t => ∫ u in a..t, f u :=
  intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) a

private theorem stationPhaseArea_eq_ordered {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    stationPhaseArea f a b = (∫ t in a..b, ∫ u in a..t, f t * conj (f u)).im := by
  unfold stationPhaseArea
  have he (t : ℝ) : (∫ u in a..t, f t * conj (f u)) = f t * conj (∫ u in a..t, f u) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (hf.intervalIntegrable a t)
  simp_rw [he]

private theorem stationPhaseArea_add {f : ℝ → ℂ} (hf : Continuous f) (a b c : ℝ) :
    stationPhaseArea f a c = stationPhaseArea f a b + stationPhaseArea f b c +
      ((∫ t in b..c, f t) * conj (∫ t in a..b, f t)).im := by
  unfold stationPhaseArea
  have hi (p q s : ℝ) : IntervalIntegrable (fun t => f t * conj (∫ u in p..t, f u)) volume q s :=
    (hf.mul (Complex.continuous_conj.comp (continuous_stationPrimitive hf p))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a a b) (hi a b c), Complex.add_im, add_assoc]
  congr 1
  have he (t : ℝ) : f t * conj (∫ u in a..t, f u) =
      f t * conj (∫ u in b..t, f u) + f t * conj (∫ u in a..b, f u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b) (hf.intervalIntegrable b t),
      map_add, mul_add, add_comm]
  simp_rw [he]
  have hRight : IntervalIntegrable (fun t => f t * conj (∫ u in a..b, f u)) volume b c :=
    (hf.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi b b c) hRight,
    Complex.add_im, intervalIntegral.integral_mul_const]

private theorem stationPhaseArea_congr {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Icc a b)) : stationPhaseArea f a b = stationPhaseArea g a b := by
  unfold stationPhaseArea
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  dsimp only
  rw [h ht]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun _ hu => h ⟨hu.1, hu.2.trans ht.2⟩

private theorem stationPhaseArea_affine (f : ℝ → ℂ) (s d a b : ℝ) (hd : 0 < d) :
    stationPhaseArea (fun t => f (t / d - s)) a b =
      d ^ 2 * stationPhaseArea f (a / d - s) (b / d - s) := by
  unfold stationPhaseArea
  simp_rw [intervalIntegral.integral_comp_div_sub f hd.ne', Complex.real_smul, map_mul, Complex.conj_ofReal]
  calc
    _ = (∫ t in a..b, (d : ℂ) * (f (t / d - s) * conj (∫ u in a / d - s..(t / d - s), f u))).im := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div_sub
        (fun t => f t * conj (∫ u in a / d - s..t, f u)) hd.ne']
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring

private theorem stationPhaseArea_neg (f : ℝ → ℂ) (a b : ℝ) :
    stationPhaseArea (fun t => -f t) a b = stationPhaseArea f a b := by
  simp only [stationPhaseArea, intervalIntegral.integral_neg, map_neg, neg_mul_neg]

private theorem stationPhaseArea_const (k : ℂ) (a b : ℝ) : stationPhaseArea (fun _ => k) a b = 0 := by
  unfold stationPhaseArea
  simp only [intervalIntegral.integral_const, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have he (t : ℝ) : k * ((t - a : ℝ) * conj k) =
      ((t - a : ℝ) : ℂ) * (Complex.normSq k : ℂ) := by rw [← Complex.mul_conj]; ring
  simp_rw [he, ← Complex.ofReal_mul]
  change (∫ t in a..b, Complex.ofRealCLM ((t - a) * Complex.normSq k)).im = 0
  have hInt : IntervalIntegrable (fun t => (t - a) * Complex.normSq k) volume a b :=
    (show Continuous (fun t => (t - a) * Complex.normSq k) by fun_prop).intervalIntegrable _ _
  rw [Complex.ofRealCLM.intervalIntegral_comp_comm hInt]
  exact Complex.ofReal_im _

private theorem stationPhaseIntegral_norm {f : ℝ → ℂ} (hf : Continuous f) (h : ∀ t, ‖f t‖ ≤ 1)
    {a b : ℝ} (hab : a ≤ b) : ‖∫ t in a..b, f t‖ ≤ b - a := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
    (intervalIntegral.integral_mono_on (μ := volume) hab (hf.norm.intervalIntegrable a b)
      intervalIntegrable_const (fun t _ => h t))

private theorem stationPhaseArea_abs_le {f : ℝ → ℂ} (hf : Continuous f) (h : ∀ t, ‖f t‖ ≤ 1)
    {a b : ℝ} (hab : a ≤ b) : |stationPhaseArea f a b| ≤ (b - a) ^ 2 := by
  let g (t : ℝ) := f t * conj (∫ u in a..t, f u)
  have hg : Continuous g := hf.mul (Complex.continuous_conj.comp (continuous_stationPrimitive hf a))
  refine (Complex.abs_im_le_norm _).trans ((intervalIntegral.norm_integral_le_integral_norm hab).trans ?_)
  have hBound (t : ℝ) (ht : t ∈ Icc a b) : ‖g t‖ ≤ b - a := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h t)).trans
      ((stationPhaseIntegral_norm hf h ht.1).trans (sub_le_sub_right ht.2 a))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, pow_two] using
    (intervalIntegral.integral_mono_on (μ := volume) hab (hg.norm.intervalIntegrable a b) intervalIntegrable_const hBound)

end QG.Scalar.Measurements.Stations
