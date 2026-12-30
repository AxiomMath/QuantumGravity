import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The scalar occupation profile of Volume I, equation `sp:I:qu:low-profile`. -/

noncomputable section

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The low occupation profile with the continuous logarithmic factor at `q = 0`. -/
def newtonColourCut (δ a j q y : ℝ) : ℝ :=
  (if q = 0 then 1 else
    Real.cos ((Real.pi / 2) *
      Real.smoothTransition (2 * Real.smoothTransition
        (4 * (Real.log (a * q / δ ^ 2) / Real.log j) + 2) - 1 / 2))) *
    (1 - Real.smoothTransition (4 / 3 * (j ^ (1 / 64 : ℝ) * y / δ ^ 2) - 1 / 3))

/-- The profile can be composed with measurable occupation variables. -/
theorem newtonColourCut_measurable (δ a j : ℝ) {X : Type*} [MeasurableSpace X]
    {q y : X → ℝ} (hq : Measurable q) (hy : Measurable y) :
    Measurable (fun x => newtonColourCut δ a j (q x) (y x)) := by
  have hs : Measurable Real.smoothTransition := Real.smoothTransition.continuous.measurable
  have hlog : Measurable (fun x => Real.log (a * q x / δ ^ 2) / Real.log j) :=
    (Real.measurable_log.comp ((hq.const_mul a).div_const (δ ^ 2))).div_const (Real.log j)
  have hinner : Measurable (fun x =>
      Real.smoothTransition (4 * (Real.log (a * q x / δ ^ 2) / Real.log j) + 2)) :=
    hs.comp ((hlog.const_mul 4).add measurable_const)
  have hcos : Measurable (fun x => Real.cos ((Real.pi / 2) *
      Real.smoothTransition (2 * Real.smoothTransition
        (4 * (Real.log (a * q x / δ ^ 2) / Real.log j) + 2) - 1 / 2))) :=
    Real.measurable_cos.comp
      ((hs.comp ((hinner.const_mul 2).sub measurable_const)).const_mul (Real.pi / 2))
  have hcut : Measurable (fun x =>
      1 - Real.smoothTransition (4 / 3 * (j ^ (1 / 64 : ℝ) * y x / δ ^ 2) - 1 / 3)) :=
    measurable_const.sub (hs.comp
      ((((hy.const_mul (j ^ (1 / 64 : ℝ))).div_const (δ ^ 2)).const_mul
        (4 / 3)).sub measurable_const))
  unfold newtonColourCut
  exact (Measurable.ite (measurableSet_eq_fun hq measurable_const)
    measurable_const hcos).mul hcut

/-- The absolute value is at most one for every real choice of parameters. -/
theorem newtonColourCut_bound (δ a j q y : ℝ) : |newtonColourCut δ a j q y| ≤ 1 := by
  let t := 4 / 3 * (j ^ (1 / 64 : ℝ) * y / δ ^ 2) - 1 / 3
  have hnonneg : 0 ≤ 1 - Real.smoothTransition t :=
    sub_nonneg.mpr (Real.smoothTransition.le_one t)
  have hle : 1 - Real.smoothTransition t ≤ 1 :=
    sub_le_self _ (Real.smoothTransition.nonneg t)
  rw [newtonColourCut, abs_mul, abs_of_nonneg hnonneg]
  calc
    _ ≤ 1 * (1 - Real.smoothTransition t) := by
      apply mul_le_mul_of_nonneg_right _ hnonneg
      split_ifs
      · simp
      · exact Real.abs_cos_le_one _
    _ ≤ 1 := by simpa only [one_mul] using hle

private theorem log_ratio_le_iff {δ a j q t : ℝ}
    (hδ : 0 < δ) (haq : 0 < a * q) (hj : 1 < j) :
    Real.log (a * q / δ ^ 2) / Real.log j ≤ t ↔ a * q ≤ δ ^ 2 * j ^ t := by
  have hδ_sq : 0 < δ ^ 2 := pow_pos hδ 2
  have hj_pos : 0 < j := zero_lt_one.trans hj
  rw [div_le_iff₀ (Real.log_pos hj), ← Real.log_rpow hj_pos,
    Real.log_le_log_iff (div_pos haq hδ_sq) (Real.rpow_pos_of_pos hj_pos t),
    div_le_iff₀ hδ_sq, mul_comm (j ^ t)]

/-- Both factors equal one on the low occupation plateau. -/
theorem newtonColourCut_one (δ a j q y : ℝ)
    (hδ : 0 < δ) (ha : 0 < a) (hj : 1 < j) (hq : 0 ≤ q)
    (hq_low : a * q ≤ δ ^ 2 * j ^ (-1 / 2 : ℝ))
    (hy_low : j ^ (1 / 64 : ℝ) * y ≤ δ ^ 2 / 4) :
    newtonColourCut δ a j q y = 1 := by
  have hy_ratio : j ^ (1 / 64 : ℝ) * y / δ ^ 2 ≤ 1 / 4 :=
    (div_le_iff₀ (pow_pos hδ 2)).2 (by linarith)
  have hy_zero : Real.smoothTransition
      (4 / 3 * (j ^ (1 / 64 : ℝ) * y / δ ^ 2) - 1 / 3) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [newtonColourCut, hy_zero, sub_zero, mul_one]
  by_cases hq_zero : q = 0
  · rw [ite_eq_left hq_zero]
  have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq_zero)
  have hlog := (log_ratio_le_iff hδ (mul_pos ha hq_pos) hj).2 hq_low
  have hinner : Real.smoothTransition
      (4 * (Real.log (a * q / δ ^ 2) / Real.log j) + 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have houter : Real.smoothTransition (2 * (0 : ℝ) - 1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  rw [ite_eq_right hq_zero, hinner, houter, mul_zero, Real.cos_zero]

/-- A nonzero profile bounds the logarithmic occupation by the upper threshold. -/
theorem newtonColourCut_active (δ a j q y : ℝ)
    (hδ : 0 < δ) (ha : 0 < a) (hj : 1 < j) (hq : 0 ≤ q)
    (hactive : newtonColourCut δ a j q y ≠ 0) :
    a * q ≤ δ ^ 2 * j ^ (-1 / 4 : ℝ) := by
  by_cases hq_zero : q = 0
  · rw [hq_zero, mul_zero]
    positivity
  have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq_zero)
  by_contra! hq_large
  have hlog : (-1 / 4 : ℝ) < Real.log (a * q / δ ^ 2) / Real.log j :=
    lt_of_not_ge fun hle =>
      (not_le_of_gt hq_large) ((log_ratio_le_iff hδ (mul_pos ha hq_pos) hj).1 hle)
  have hinner : Real.smoothTransition
      (4 * (Real.log (a * q / δ ^ 2) / Real.log j) + 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have houter : Real.smoothTransition (2 * (1 : ℝ) - 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  apply hactive
  rw [newtonColourCut, ite_eq_right hq_zero, hinner, houter, mul_one, Real.cos_pi_div_two, zero_mul]

end QG.Scalar.Fields
