import QG.Boson.TensorTests.Screen
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor

/-! The physical T₀ and divided energy multiplier on one outside annulus. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Classical ENNReal

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.TensorTests Recognition

def responseCalibrationOutsideAnnulus (s : ℝ) : Set Space3 :=
  (fun p : Space3 => ‖p‖) ⁻¹' Ico s (2 * s)

theorem responseCalibration_outsideAnnulus_measurable (s : ℝ) :
    MeasurableSet (responseCalibrationOutsideAnnulus s) :=
  measurableSet_Ico.preimage measurable_norm

/-- The annular T₀ times the divided square root of the unit momentum energy. The stage's
radial band is `B`. The physical screen is supplied by the coordinate modes separately. -/
def responseCalibrationOutsideWeight (hbar s r : ℝ) (B : Set Space3) : Space3 → ℝ :=
  (responseCalibrationOutsideAnnulus s ∩ B).indicator fun p =>
    min 1 (Real.sqrt ‖p‖)⁻¹ * Real.sqrt (hbar * ‖p‖) / r

theorem responseCalibration_outsideWeight_measurable (hbar s r : ℝ) {B : Set Space3}
    (hB : MeasurableSet B) : Measurable (responseCalibrationOutsideWeight hbar s r B) := by
  apply Measurable.indicator _ ((responseCalibration_outsideAnnulus_measurable s).inter hB)
  have hsqrt := Real.continuous_sqrt.measurable
  exact (measurable_const.min (hsqrt.comp measurable_norm).inv).mul
    (hsqrt.comp (measurable_const.mul measurable_norm)) |>.div_const r

theorem responseCalibration_outsideWeight_nonneg {hbar s r : ℝ} (hr : 0 ≤ r)
    (B : Set Space3) (p : Space3) : 0 ≤ responseCalibrationOutsideWeight hbar s r B p := by
  unfold responseCalibrationOutsideWeight
  by_cases hp : p ∈ responseCalibrationOutsideAnnulus s ∩ B
  · rw [indicator_of_mem hp]
    exact div_nonneg (mul_nonneg (le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)) hr
  · rw [indicator_of_notMem hp]

/-- The pointwise square bound uses the annular count marker, with no
dependence on the outer band, total count, center or width. -/
theorem responseCalibration_outsideWeight_sq_le {hbar s r : ℝ} (hh : 0 ≤ hbar)
    (hs : 0 < s) (B : Set Space3) (p : Space3) :
    responseCalibrationOutsideWeight hbar s r B p ^ 2 ≤
      (2 * hbar * (min 1 s⁻¹ * s) / r^2) *
        (if p ∈ responseCalibrationOutsideAnnulus s then 1 else 0) := by
  unfold responseCalibrationOutsideWeight
  by_cases hp : p ∈ responseCalibrationOutsideAnnulus s ∩ B
  · rw [indicator_of_mem hp, ite_eq_left hp.1, mul_one, div_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hh (norm_nonneg _))]
    have hp' : s ≤ ‖p‖ ∧ ‖p‖ < 2*s := hp.1
    let T := min 1 (Real.sqrt ‖p‖)⁻¹
    have hT : 0 ≤ T := le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have ht : T ^ 2 ≤ min 1 s⁻¹ := by
      apply le_min
      · simpa only [one_pow] using pow_le_pow_left₀ hT (min_le_left _ _) 2
      · refine (pow_le_pow_left₀ hT (min_le_right _ _) 2).trans ?_
        rw [inv_pow, Real.sq_sqrt (norm_nonneg p)]
        exact inv_anti₀ hs hp'.1
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ min 1 s⁻¹ * (hbar * (2 * s)) :=
        mul_le_mul ht (mul_le_mul_of_nonneg_left hp'.2.le hh)
          (mul_nonneg hh (norm_nonneg _)) (le_min zero_le_one (inv_nonneg.mpr hs.le))
      _ = _ := by ring
  · rw [indicator_of_notMem hp, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh)
      (mul_nonneg (le_min zero_le_one (inv_nonneg.mpr hs.le)) hs.le)) (sq_nonneg _))
      (by split <;> norm_num)

private theorem outsideWeight_bound {hbar s r : ℝ} (hh : 0 ≤ hbar) (hs : 0 < s)
    (hr : 0 ≤ r) (B : Set Space3) (p : Space3) :
    ‖responseCalibrationOutsideWeight hbar s r B p‖ ≤
      Real.sqrt (2 * hbar * (min 1 s⁻¹ * s) / r^2) := by
  let C := 2 * hbar * (min 1 s⁻¹ * s) / r^2
  have hC : 0 ≤ C := by positivity
  rw [Real.norm_of_nonneg (responseCalibration_outsideWeight_nonneg hr B p)]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hC]
  refine (responseCalibration_outsideWeight_sq_le hh hs B p).trans ?_
  exact mul_le_of_le_one_right hC (by split <;> norm_num)

theorem responseCalibration_outsideWeight_memLp {hbar s r : ℝ} (hh : 0 ≤ hbar)
    (hs : 0 < s) (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B) :
    MemLp (fun p => (responseCalibrationOutsideWeight hbar s r B p : ℂ)) 2 volume := by
  let A := responseCalibrationOutsideAnnulus s ∩ B
  have hA : MeasurableSet A := (responseCalibration_outsideAnnulus_measurable s).inter hB
  let g (p : Space3) : ℂ := ↑(min 1 (Real.sqrt ‖p‖)⁻¹ * Real.sqrt (hbar * ‖p‖) / r : ℝ)
  have hg : Measurable g := by
    have hsqrt := Real.continuous_sqrt.measurable
    exact ((measurable_const.min (hsqrt.comp measurable_norm).inv).mul
      (hsqrt.comp (measurable_const.mul measurable_norm)) |>.div_const r).complex_ofReal
  have hfin : volume A < ∞ := by
    refine (measure_mono (t := Metric.closedBall 0 (2*s)) ?_).trans_lt measure_closedBall_lt_top
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (show ‖p‖ < 2*s from hp.1.2).le
  have : IsFiniteMeasure ((volume : Measure Space3).restrict A) := ⟨by simpa using hfin⟩
  have he : (fun p => (responseCalibrationOutsideWeight hbar s r B p : ℂ)) = A.indicator g := by
    funext p
    by_cases hp : p ∈ A <;> simp [responseCalibrationOutsideWeight, A, g, hp]
  rw [he, memLp_indicator_iff_restrict hA.nullMeasurableSet]
  refine MemLp.of_bound hg.aestronglyMeasurable (Real.sqrt (2 * hbar * (min 1 s⁻¹ * s) / r^2)) ?_
  filter_upwards [ae_restrict_mem hA] with p hp
  have h := outsideWeight_bound hh hs hr B p
  rw [responseCalibrationOutsideWeight, indicator_of_mem hp] at h
  simpa only [g, Complex.norm_real] using h

private theorem screenCoordinate_norm_le_one (a d : Component) (p : Space3) :
    ‖screenCoordinate a p d‖ ≤ 1 := by
  by_cases hp : p = 0
  · subst p
    rcases a with a | a <;> rcases d with d | d
    · rcases a with ⟨i,j⟩
      rcases d with ⟨i',j'⟩
      simp [screenCoordinate]
    all_goals simp [screenCoordinate]
  · have h := congrArg Complex.re (screenCoordinate_pair hp (screenCoordinate_screen a p) a)
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re] at h
    have hle (b : Component) : ‖screenCoordinate a p b‖^2 ≤ (screenCoordinate a p a).re := by
      rw [← h]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖screenCoordinate a p j‖) (Finset.mem_univ b)
    have hd := (hle a).trans (Complex.re_le_norm (screenCoordinate a p a))
    have ha : ‖screenCoordinate a p a‖ ≤ 1 := by nlinarith [norm_nonneg (screenCoordinate a p a)]
    have hsq := (hle d).trans ((Complex.re_le_norm _).trans ha)
    nlinarith [norm_nonneg (screenCoordinate a p d)]

/-- The physical component probe is the projection of its Cartesian
coordinate onto the screen, multiplied by the exact outside weight. -/
def responseCalibrationOutsideProbe (hbar s r : ℝ) (B : Set Space3) (a : Component) : Amp :=
  fun p d => (responseCalibrationOutsideWeight hbar s r B p : ℂ) * screenCoordinate a p d

theorem responseCalibration_outsideProbe_amplitude {hbar s r : ℝ} (hh : 0 ≤ hbar)
    (hs : 0 < s) (hr : 0 ≤ r) {B : Set Space3} (hB : MeasurableSet B) (a : Component) :
    Amplitude (responseCalibrationOutsideProbe hbar s r B a) := by
  refine ⟨fun d => ?_, ae_of_all _ fun p => screen_smul _ (screenCoordinate_screen a p)⟩
  let F (p : Space3) := (responseCalibrationOutsideWeight hbar s r B p : ℂ)
  have hF : MemLp F 2 volume := responseCalibration_outsideWeight_memLp hh hs hr hB
  refine hF.norm.mono' (hF.aestronglyMeasurable.mul
    (measurable_screenCoordinate a d).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  change ‖F p * screenCoordinate a p d‖ ≤ ‖F p‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (screenCoordinate_norm_le_one a d p)

end QG.Scalar.Fields
