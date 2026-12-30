import QG.ScalarModel.BlackHoles.Train
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Smooth positive-band packets whose squared profiles periodize to a constant. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped ComplexConjugate ContDiff Interval

namespace QG.Scalar.Binding

private def receiptAngle (e x : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (x / e)

private theorem receiptAngle_zero {e x : ℝ} (he : 0 < e) (hx : x ≤ 0) :
    receiptAngle e x = 0 := by
  simp [receiptAngle, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx he.le)]

private theorem receiptAngle_halfPi {e x : ℝ} (he : 0 < e) (hx : e ≤ x) :
    receiptAngle e x = Real.pi / 2 := by
  simp [receiptAngle, Real.smoothTransition.one_of_one_le ((le_div_iff₀ he).2 (by simpa using hx))]

/-- The packet starts at `a`, has period `d`, and changes over entrance and exit widths `e`. -/
def receiptPacketProfile (a d e k : ℝ) : ℝ :=
  (Real.sqrt d)⁻¹ * Real.sin (receiptAngle e (k - a)) * Real.cos (receiptAngle e (k - a - d))

theorem receiptPacketProfile_smooth (a d e : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (receiptPacketProfile a d e) := by
  have h (b : ℝ) : ContDiff ℝ n (fun k : ℝ => receiptAngle e (k - b)) := by
    change ContDiff ℝ n (fun k : ℝ => Real.pi / 2 * Real.smoothTransition ((k - b) / e))
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hl : ContDiff ℝ n (fun k : ℝ => receiptAngle e (k - a - d)) := by
    convert h (a + d) using 2
    congr 1
    ring
  exact (contDiff_const.mul (h a).sin).mul hl.cos

theorem receiptPacketProfile_support {a d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    Function.support (receiptPacketProfile a d e) = Ioo a (a + d + e) := by
  ext k
  rw [Function.mem_support, mem_Ioo]
  constructor
  · intro hk
    refine ⟨lt_of_not_ge fun h => hk ?_, lt_of_not_ge fun h => hk ?_⟩
    · simp [receiptPacketProfile, receiptAngle_zero he (sub_nonpos.mpr h)]
    · simp [receiptPacketProfile, receiptAngle_halfPi he (show e ≤ k - a - d by linarith)]
  · intro hk
    have hsin : 0 < Real.sin (receiptAngle e (k - a)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos Real.pi_div_two_pos (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hk.1) he))
      · exact (mul_le_of_le_one_right Real.pi_div_two_pos.le (Real.smoothTransition.le_one _)).trans_lt
          (half_lt_self Real.pi_pos)
    have hcos : 0 < Real.cos (receiptAngle e (k - a - d)) := by
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans_le
        (mul_nonneg Real.pi_div_two_pos.le (Real.smoothTransition.nonneg _)), ?_⟩
      exact (mul_lt_mul_of_pos_left (Real.smoothTransition.lt_one_of_lt_one
        ((div_lt_iff₀ he).2 (by linarith [hk.2]))) Real.pi_div_two_pos).trans_eq (mul_one _)
    exact (mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hd)) hsin) hcos).ne'

theorem receiptPacketProfile_tsupport {a d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    tsupport (receiptPacketProfile a d e) = Icc a (a + d + e) := by
  rw [tsupport, receiptPacketProfile_support hd he, closure_Ioo (by linarith : a ≠ a + d + e)]

theorem receiptPacketProfile_plateau {a d e k : ℝ} (he : 0 < e) (hk : k ∈ Icc (a + e) (a + d)) :
    receiptPacketProfile a d e k = (Real.sqrt d)⁻¹ := by
  simp [receiptPacketProfile, receiptAngle_halfPi he (show e ≤ k - a by linarith [hk.1]),
    receiptAngle_zero he (show k - a - d ≤ 0 by linarith [hk.2])]

theorem receiptPacketProfile_density_le {a d e : ℝ} (hd : 0 < d) (k : ℝ) :
    receiptPacketProfile a d e k ^ 2 * d ≤ 1 := by
  have hg : |receiptPacketProfile a d e k| ≤ (Real.sqrt d)⁻¹ := by
    rw [receiptPacketProfile, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt d)⁻¹)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hg 2) hd.le
  rwa [sq_abs, inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne'] at hs

/-- The two shifted squared amplitudes sum to the uniform density on one period. -/
theorem receiptPacketProfile_sq_add_shift {a d e k : ℝ} (he : 0 < e) (hed : e ≤ d)
    (hk : k ∈ Icc a (a + d)) :
    receiptPacketProfile a d e k ^ 2 + receiptPacketProfile a d e (k + d) ^ 2 = 1 / d := by
  have hd := he.trans_le hed
  rw [receiptPacketProfile, receiptPacketProfile,
    receiptAngle_zero he (show k - a - d ≤ 0 by linarith [hk.2]),
    receiptAngle_halfPi he (show e ≤ k + d - a by linarith [hk.1]),
    show k + d - a - d = k - a by ring,
    Real.cos_zero, Real.sin_pi_div_two, mul_one, mul_one]
  calc
    _ = ((Real.sqrt d)⁻¹) ^ 2 * (Real.sin (receiptAngle e (k - a)) ^ 2 +
        Real.cos (receiptAngle e (k - a)) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one, inv_pow, Real.sq_sqrt hd.le, one_div]

private def receiptPhase (d : ℝ) (n : ℤ) (k : ℝ) : ℂ := cis (k * (n : ℝ) * (2 * Real.pi / d))

private theorem receiptPhase_period {d : ℝ} (hd : 0 < d) (n : ℤ) (k : ℝ) :
    receiptPhase d n (k + d) = receiptPhase d n k := by
  have harg : (k + d) * (n : ℝ) * (2 * Real.pi / d) =
      k * (n : ℝ) * (2 * Real.pi / d) + 2 * Real.pi * (n : ℝ) := by
    field_simp [hd.ne']
  have hn : Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    push_cast
    ring
  rw [receiptPhase, harg, cis, Complex.ofReal_add, mul_add, Complex.exp_add, hn, mul_one]
  rfl

private theorem receiptPhase_uniform_integral (a : ℝ) {d : ℝ} (hd : 0 < d) (n : ℤ) :
    (∫ k in a..a + d, (1 / (d : ℂ)) * receiptPhase d n k) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [receiptPhase, cis, Complex.real_smul, hd.ne']
  · let c : ℂ := Complex.I * (n : ℂ) * ((2 * Real.pi / d : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn))
      (Complex.ofReal_ne_zero.mpr (div_ne_zero (by positivity) hd.ne'))
    have hformula (k : ℝ) : receiptPhase d n k = Complex.exp (c * k) := by
      unfold receiptPhase cis c
      push_cast
      congr 1
      ring
    have hcancel : Complex.exp (c * ((a + d : ℝ) : ℂ)) = Complex.exp (c * a) := by
      rw [← hformula, ← hformula, receiptPhase_period hd]
    simp only [hn, ite_false, hformula, intervalIntegral.integral_const_mul,
      integral_exp_mul_complex hc, hcancel, sub_self, zero_div, mul_zero]

/-- Exact Fourier spacing for all integer translates, including normalization at zero. -/
theorem receiptPacketProfile_spacing {a d e : ℝ} (he : 0 < e) (hed : e ≤ d) (n : ℤ) :
    (∫ k, (receiptPacketProfile a d e k : ℂ) ^ 2 * cis (k * (n : ℝ) * (2 * Real.pi / d))) =
      if n = 0 then 1 else 0 := by
  let g := receiptPacketProfile a d e
  let f := fun k => (g k : ℂ) ^ 2 * receiptPhase d n k
  have hd := he.trans_le hed
  have hf : Continuous f := by
    have hg := (receiptPacketProfile_smooth a d e 0).continuous
    exact ((Complex.continuous_ofReal.comp hg).pow 2).mul (by unfold receiptPhase cis; fun_prop)
  have hfshift : Continuous (fun k : ℝ => f (k + d)) := hf.comp (continuous_id.add continuous_const)
  have hsupport : Function.support f ⊆ Ioc a (a + d + d) := by
    intro k hk
    have hgk : k ∈ Function.support g := by
      exact Function.mem_support.mpr fun hz => (Function.mem_support.mp hk) (by simp [f, hz])
    rw [show g = receiptPacketProfile a d e from rfl, receiptPacketProfile_support hd he] at hgk
    exact ⟨hgk.1, by linarith [hgk.2]⟩
  change (∫ k, f k) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupport,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a (a + d)) (hf.intervalIntegrable (a + d) (a + d + d)),
    ← intervalIntegral.integral_comp_add_right f d (a := a) (b := a + d),
    ← intervalIntegral.integral_add (hf.intervalIntegrable a (a + d))
      (hfshift.intervalIntegrable a (a + d)),
    ← receiptPhase_uniform_integral a hd n]
  apply intervalIntegral.integral_congr
  intro k hk
  rw [uIcc_of_le (by linarith : a ≤ a + d)] at hk
  simp only [f, receiptPhase_period hd]
  rw [← add_mul, show (g k : ℂ) ^ 2 + (g (k + d) : ℂ) ^ 2 = 1 / (d : ℂ) by
    exact_mod_cast receiptPacketProfile_sq_add_shift he hed hk]

/-- A canonical band packet with prescribed start, period, and transition width. -/
def receiptBandPackets {a d e : ℝ} (ha : 0 < a) (he : 0 < e) (hed : e ≤ d) : BandPackets where
  g := receiptPacketProfile a d e
  sep := 2 * Real.pi / d
  positive := by
    have hd := he.trans_le hed
    have hs : tsupport (fun k => (receiptPacketProfile a d e k : ℂ)) ⊆ Icc a (a + d + e) := by
      have hcoe : Function.support (fun k => (receiptPacketProfile a d e k : ℂ)) =
          Function.support (receiptPacketProfile a d e) := by
        ext k
        simp [Function.mem_support]
      unfold tsupport
      rw [hcoe]
      change tsupport (receiptPacketProfile a d e) ⊆ _
      rw [receiptPacketProfile_tsupport hd he]
    exact ⟨by positivity, fun j => Complex.ofRealCLM.contDiff.comp (receiptPacketProfile_smooth a d e j),
      isCompact_Icc.of_isClosed_subset isClosed_closure hs, hs.trans fun k hk => ha.trans_le hk.1⟩
  spacing := receiptPacketProfile_spacing he hed

/-- The exact topological support, including both endpoints. -/
theorem receiptBandPackets_tsupport {a d e : ℝ} (ha : 0 < a) (he : 0 < e) (hed : e ≤ d) :
    tsupport (receiptBandPackets ha he hed).g = Icc a (a + d + e) :=
  receiptPacketProfile_tsupport (he.trans_le hed) he

/-- The lower support endpoint is the start used for the receipt's charge. -/
theorem receiptBandPackets_support_endpoints {a d e : ℝ} (ha : 0 < a) (he : 0 < e) (hed : e ≤ d) :
    sInf (tsupport (receiptBandPackets ha he hed).g) = a ∧
      sSup (tsupport (receiptBandPackets ha he hed).g) = a + d + e := by
  have hd := he.trans_le hed
  have hab : a ≤ a + d + e := by linarith
  rw [receiptBandPackets_tsupport ha he hed, csInf_Icc hab, csSup_Icc hab]
  exact ⟨rfl, rfl⟩

/-- The train's spectral weight `2π/sep` integrates to exactly one period. -/
theorem receiptBandPackets_integral_density {a d e : ℝ} (ha : 0 < a) (he : 0 < e) (hed : e ≤ d) :
    (∫ k, (receiptBandPackets ha he hed).g k ^ 2 * (2 * Real.pi / (receiptBandPackets ha he hed).sep)) = d := by
  have hd := he.trans_le hed
  have hn := receiptPacketProfile_spacing (a := a) he hed 0
  have hm : (∫ k, receiptPacketProfile a d e k ^ 2) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Int.cast_zero, mul_zero, zero_mul, cis, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      ite_true, ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_one] using hn
  change (∫ k, receiptPacketProfile a d e k ^ 2 * (2 * Real.pi / (2 * Real.pi / d))) = d
  rw [show 2 * Real.pi / (2 * Real.pi / d) = d by field_simp [hd.ne', Real.pi_ne_zero],
    integral_mul_const, hm, one_mul]

/-- Equal transition and period widths recover the two-period packet. -/
theorem receiptBandPackets_equalWidths {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    tsupport (receiptBandPackets ha hd le_rfl).g = Icc a (a + 2 * d) ∧
      (receiptBandPackets ha hd le_rfl).sep = 2 * Real.pi / d := by
  refine ⟨?_, rfl⟩
  rw [receiptBandPackets_tsupport ha hd le_rfl, show a + d + d = a + 2 * d by ring]

/-- The canonical translated waves have diagonal Gram matrix on positive Lebesgue frequencies. -/
theorem bandWave_orthogonal (G : BandPackets) (i j : ℕ) :
    waveGram (bandWave G i) (bandWave G j) = if i = j then 1 else 0 := by
  let f := fun k : ℝ => conj (bandWave G i k) * bandWave G j k
  have hsupport : Function.support f ⊆ Ioi 0 := by
    intro k hk
    have hg : (G.g k : ℂ) ≠ 0 := fun h => (Function.mem_support.mp hk) (by simp [f, bandWave, h])
    exact G.positive.2.2.2 (subset_closure (Function.mem_support.mpr hg))
  have hconj (x : ℝ) : conj (cis x) = cis (-x) := by simp [cis, ← Complex.exp_conj]
  have hadd (x y : ℝ) : cis (x + y) = cis x * cis y := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hpoint (k : ℝ) : f k = (G.g k : ℂ) ^ 2 * cis (k * (((i : ℤ) - j : ℤ) : ℝ) * G.sep) := by
    simp only [f, bandWave, map_mul, Complex.conj_ofReal, hconj]
    calc
      _ = (G.g k : ℂ) ^ 2 * (cis (-(-k * i * G.sep)) * cis (-k * j * G.sep)) := by ring
      _ = _ := by
        rw [← hadd]
        apply congrArg (fun x : ℝ => (G.g k : ℂ) ^ 2 * cis x)
        push_cast
        ring
  change (∫ k in Ioi 0, f k) = _
  rw [← integral_indicator measurableSet_Ioi, indicator_eq_self.mpr hsupport]
  simp_rw [hpoint]
  rw [G.spacing]
  simp [sub_eq_zero]

end QG.Scalar.Binding
