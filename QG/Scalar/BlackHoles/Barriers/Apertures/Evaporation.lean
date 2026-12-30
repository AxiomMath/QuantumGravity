import QG.Canonical.BlackHoles.Collapse
import QG.Scalar.BlackHoles.Barriers.Apertures.Rates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The normalized evaporation law on the full interval before extinction. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (alpha powerBound Barrier occupation sigmaRate boson)
open QG.Canonical.BH
open scoped Topology

namespace QG.Scalar.Barriers

variable {J : ℝ} (a : Pair J) (F : Barrier) (i : Bool)

theorem mf_bounds : mf a i ∈ Ioo (31 / 32 : ℝ) 1 := (a.calibration i).1

theorem mf_pos : 0 < mf a i := lt_trans (by norm_num) (mf_bounds a i).1

theorem mf_cube : mf a i ^ 3 ∈ Ioo (9 / 10 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := mf_bounds a i
  constructor
  · exact lt_trans (by norm_num : (9 / 10 : ℝ) < (31 / 32 : ℝ) ^ 3)
      (pow_lt_pow_left₀ hl (by norm_num) (by decide))
  · simpa only [one_pow] using pow_lt_pow_left₀ hu (mf_pos a i).le (by decide : (3 : ℕ) ≠ 0)

theorem sourceEnd_bounds : sourceEnd a i ∈ Ioo 180 200 := by
  obtain ⟨hl, hu⟩ := mf_cube a i
  unfold sourceEnd
  constructor <;> linarith

theorem sourceEnd_before_extinction (h : alpha F < 1 / 600) :
    sourceEnd a i < extinction a F i := by
  have hα := alpha_pos F
  rw [extinction, lt_div_iff₀ (by positivity), sourceEnd]
  nlinarith only [mul_lt_mul_of_pos_right h (pow_pos (mf_pos a i) 3)]

theorem mass_cubic_pos {y : ℝ} (hy : y < extinction a F i) :
    0 < mf a i ^ 3 - 3 * alpha F * y := by
  have hα := alpha_pos F
  rw [extinction, lt_div_iff₀ (by positivity)] at hy
  linarith

theorem mass_pos {y : ℝ} (hy : y < extinction a F i) : 0 < muLaw a F i y :=
  Real.rpow_pos_of_pos (mass_cubic_pos a F i hy) _

theorem mass_cube {y : ℝ} (hy : y < extinction a F i) :
    muLaw a F i y ^ 3 = mf a i ^ 3 - 3 * alpha F * y := by
  unfold muLaw
  simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow
    (mass_cubic_pos a F i hy).le (by decide : (3 : ℕ) ≠ 0)

theorem mass_initial : muLaw a F i 0 = mf a i := by
  simpa only [muLaw, mul_zero, sub_zero, Nat.cast_ofNat, one_div] using
    Real.pow_rpow_inv_natCast (mf_pos a i).le (by decide : (3 : ℕ) ≠ 0)

theorem mass_extinction : muLaw a F i (extinction a F i) = 0 := by
  have hα := alpha_pos F
  rw [muLaw, extinction, mul_div_cancel₀ _ (by positivity : 3 * alpha F ≠ 0), sub_self,
    Real.zero_rpow (by norm_num)]

theorem mass_smooth (j : ℕ) : ContDiffOn ℝ j (muLaw a F i) (Iio (extinction a F i)) :=
  (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).rpow_const_of_ne
    (fun _ hy => (mass_cubic_pos a F i hy).ne')

theorem mass_deriv {y : ℝ} (hy : y < extinction a F i) :
    HasDerivAt (muLaw a F i) (-(alpha F / muLaw a F i y ^ 2)) y := by
  have hp := mass_cubic_pos a F i hy
  have hm := mass_pos a F i hy
  have hd := ((hasDerivAt_const_mul (x := y) (3 * alpha F)).const_sub
    (mf a i ^ 3)).rpow_const (p := 1 / 3) (Or.inl hp.ne')
  rw [Real.rpow_sub_one hp.ne'] at hd
  change HasDerivAt (muLaw a F i) (-(3 * alpha F) * (1 / 3) *
    (muLaw a F i y / (mf a i ^ 3 - 3 * alpha F * y))) y at hd
  rw [← mass_cube a F i hy] at hd
  convert hd using 1
  field_simp

theorem mass_decreasing : StrictAntiOn (muLaw a F i) (Iio (extinction a F i)) := by
  intro y _ t ht h
  have hα := alpha_pos F
  apply Real.rpow_lt_rpow (mass_cubic_pos a F i ht).le _ (by norm_num)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left h (by positivity)) _

theorem mass_integral {u v : ℝ} (huv : u ≤ v) (hv : v < extinction a F i) :
    (∫ y in u..v, alpha F / muLaw a F i y ^ 2) = muLaw a F i u - muLaw a F i v := by
  have hs : uIcc u v ⊆ Iio (extinction a F i) := by
    rw [uIcc_of_le huv]
    exact fun _ h => h.2.trans_lt hv
  have hc : ContinuousOn (fun y => alpha F / muLaw a F i y ^ 2) (uIcc u v) :=
    continuousOn_const.div (((mass_smooth a F i 1).continuousOn.mono hs).pow 2)
      fun _ h => pow_ne_zero 2 (mass_pos a F i (hs h)).ne'
  have hd : ∀ y ∈ uIcc u v, HasDerivAt (fun t => -muLaw a F i t)
      (alpha F / muLaw a F i y ^ 2) y := fun y hy => by
    have hh := (mass_deriv a F i (hs hy)).neg
    rw [neg_neg] at hh
    exact hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

theorem mass_band (h : alpha F < 1 / 12500) {y : ℝ} (hy : y ∈ Icc 0 (sourceEnd a i)) :
    muLaw a F i y ∈ Icc (49 / 50 * mf a i) (mf a i) := by
  have ht := hy.2.trans_lt (sourceEnd_before_extinction a F i (by linarith))
  have hm := mf_pos a i
  have ha := alpha_pos F
  have hp := mass_pos a F i ht
  have hc := mass_cube a F i ht
  have hx : y ≤ 200 * mf a i ^ 3 := hy.2
  constructor
  · apply le_of_not_gt
    intro hlt
    have h1 := pow_lt_pow_left₀ hlt hp.le (by decide : (3 : ℕ) ≠ 0)
    have h2 := mul_lt_mul_of_pos_right h (pow_pos hm 3)
    have h3 := mul_le_mul_of_nonneg_left hx ha.le
    nlinarith only [h1, h2, h3, hc, pow_pos hm 3]
  · exact le_of_not_gt fun hgt => by
      have h1 := pow_lt_pow_left₀ hgt hm.le (by decide : (3 : ℕ) ≠ 0)
      nlinarith only [h1, hc, mul_nonneg ha.le hy.1]

private theorem entropy_primitive_deriv {y : ℝ} (ht : y < extinction a F i) :
    HasDerivAt (fun t => sigmaRate F / (2 * alpha F) * (mf a i ^ 2 - muLaw a F i t ^ 2))
      (sigmaRate F / muLaw a F i y) y := by
  have hα := alpha_pos F
  have hm := mass_pos a F i ht
  convert (((mass_deriv a F i ht).pow 2).const_sub
    (mf a i ^ 2)).const_mul (sigmaRate F / (2 * alpha F)) using 1
  norm_num
  field_simp

theorem oldEntropy_deriv {y : ℝ} (hy : y < sourceEnd a i) (ht : y < extinction a F i) :
    HasDerivAt (oldEntropy a F i) (sigmaRate F / muLaw a F i y) y := by
  apply (entropy_primitive_deriv a F i ht).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hy] with t h
  rw [oldEntropy, min_eq_left h.le]

theorem oldEntropy_integral {u v : ℝ} (huv : u ≤ v)
    (hv : v ≤ sourceEnd a i) (ht : v < extinction a F i) :
    (∫ y in u..v, sigmaRate F / muLaw a F i y) =
      oldEntropy a F i v - oldEntropy a F i u := by
  let G := fun t => sigmaRate F / (2 * alpha F) * (mf a i ^ 2 - muLaw a F i t ^ 2)
  have hs : uIcc u v ⊆ Iio (extinction a F i) := by
    rw [uIcc_of_le huv]
    exact fun _ h => h.2.trans_lt ht
  have hc : ContinuousOn (fun y => sigmaRate F / muLaw a F i y) (uIcc u v) :=
    continuousOn_const.div ((mass_smooth a F i 1).continuousOn.mono hs)
      fun _ h => (mass_pos a F i (hs h)).ne'
  have hd : ∀ y ∈ uIcc u v, HasDerivAt G (sigmaRate F / muLaw a F i y) y :=
    fun _ hy => entropy_primitive_deriv a F i (hs hy)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    oldEntropy, oldEntropy, min_eq_left hv, min_eq_left (huv.trans hv)]

end QG.Scalar.Barriers
