import QG.Scalar.Scattering.Radial.RadialStarCorrection
import QG.Scalar.Scattering.Collision.Angular.AngularSchur

/-! Freezing the canonical symmetric star width on each output log-mass strip. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

def starStrip (k : ℤ) : Set ℝ := Ico (k : ℝ) ((k : ℝ) + 1)

def starStripInput (k : ℤ) : Set ℝ := Ico ((k : ℝ) - 1) ((k : ℝ) + 2)

instance starStripInput_finite (k : ℤ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (starStripInput k)) := by
  unfold starStripInput
  infer_instance

def starStripWidth (k : ℤ) : ℝ := min 1 (Real.exp ((k : ℝ) / 2))

theorem starStripWidth_valid (k : ℤ) : WidthValid (some (starStripWidth k)) :=
  ⟨lt_min one_pos (Real.exp_pos _), min_le_left _ _⟩

theorem starStripInput_mem_of_near {k : ℤ} {x y : ℝ} (hx : x ∈ starStrip k)
    (hxy : |x - y| < 1) : y ∈ starStripInput k := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hxy
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem abs_sub_lt_one_of_kernel_ne (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    {x y : ℝ} (hn : kernel ϑ w x y ≠ 0) : |x - y| < 1 := by
  obtain ⟨hp, h₁⟩ := effectiveWidth_bounds hw x y
  have hv : ϑ.value ((x - y) / effectiveWidth w x y) ≠ 0 := by
    intro h
    exact hn (by simp [kernel, h])
  have hs := abs_lt.mpr (ϑ.support (subset_closure hv))
  rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, one_mul] at hs
  exact hs.trans_le h₁

private theorem cutoff_zero_of_abs_ge_one (ϑ : Cutoff) {z : ℝ} (hz : 1 ≤ |z|) :
    ϑ.value z = 0 := by
  by_contra hn
  exact hz.not_gt (abs_lt.mpr (ϑ.support (subset_closure hn)))

private theorem width_ratio (k : ℤ) {x y : ℝ} (hx : x ∈ starStrip k)
    (hxy : |x - y| < 1) :
    starStripWidth k / Real.exp 1 ≤ effectiveWidth none x y ∧
      effectiveWidth none x y ≤ Real.exp 1 * starStripWidth k := by
  let a := (k : ℝ) / 2
  let b := (x + y) / 4
  let E := Real.exp 1
  have hE : 1 ≤ E := Real.one_le_exp (by norm_num)
  have hl : a - 1 ≤ b := by
    dsimp only [a, b]
    linarith [hx.1, (abs_lt.mp hxy).2]
  have hu : b ≤ a + 1 := by
    dsimp only [a, b]
    linarith [hx.2, (abs_lt.mp hxy).1]
  change min 1 (Real.exp a) / E ≤ min 1 (Real.exp b) ∧
    min 1 (Real.exp b) ≤ E * min 1 (Real.exp a)
  rw [← min_div_div_right (Real.exp_pos 1).le, mul_min_of_nonneg _ _ (Real.exp_pos 1).le]
  constructor
  · apply le_min
    · exact (min_le_left _ _).trans (div_le_one (Real.exp_pos 1) |>.mpr hE)
    · refine (min_le_right _ _).trans ?_
      rw [← Real.exp_sub]
      exact Real.exp_le_exp.mpr hl
  · apply le_min
    · simpa only [mul_one] using (min_le_left (1 : ℝ) (Real.exp b)).trans hE
    · refine (min_le_right _ _).trans ?_
      rw [← Real.exp_add, add_comm]
      exact Real.exp_le_exp.mpr hu

theorem radialCutoff_bounds (ϑ : Cutoff) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ z, |ϑ.value z| ≤ M) ∧ (∀ z, |z| < δ → ϑ.value z = 1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ϑ.smooth 0).continuous.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhds_iff.mp ϑ.near_zero
  refine ⟨M, min r 1, hM₀, lt_min hr one_pos, min_le_right _ _, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ Icc (-1 : ℝ) 1
    · exact hM z hz
    · have ha : 1 ≤ |z| := by
        by_contra h
        exact hz ⟨(abs_lt.mp (lt_of_not_ge h)).1.le, (abs_lt.mp (lt_of_not_ge h)).2.le⟩
      rw [cutoff_zero_of_abs_ge_one ϑ ha, abs_zero]
      exact hM₀
  · intro z hz
    exact hnear (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      (hz.trans_le (min_le_left r 1)))

/-- The regular difference on one output strip. It is extended by zero
outside that strip so that the same two-sided estimate applies everywhere. -/
def starStripDifference (ϑ : Cutoff) (k : ℤ) (x y : ℝ) : ℝ :=
  (starStrip k).indicator
    (fun x => kernel ϑ none x y - kernel ϑ (some (starStripWidth k)) x y) x

theorem starStripDifference_measurable (ϑ : Cutoff) (k : ℤ) :
    Measurable (Function.uncurry (starStripDifference ϑ k)) := by
  have h (w : Option ℝ) : Measurable (fun p : ℝ × ℝ => kernel ϑ w p.1 p.2) := by
    have hW : Continuous (fun p : ℝ × ℝ => effectiveWidth w p.1 p.2) := by
      cases w <;> unfold effectiveWidth <;> fun_prop
    have harg := (measurable_fst.sub measurable_snd).div hW.measurable
    exact ((ϑ.smooth 0).continuous.measurable.comp harg).div
      (measurable_const.mul (measurable_fst.sub measurable_snd))
  convert (h none |>.sub (h (some (starStripWidth k)))).indicator
    (measurable_fst measurableSet_Ico : MeasurableSet
      (Prod.fst ⁻¹' starStrip k : Set (ℝ × ℝ))) using 1
  ext p
  simp only [Function.uncurry, starStripDifference]
  by_cases hp : p.1 ∈ starStrip k
  · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Prod.fst ⁻¹' starStrip k from hp)]
    rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Prod.fst ⁻¹' starStrip k from hp)]

theorem starStripDifference_zero_of_far (ϑ : Cutoff) {k : ℤ} {x y : ℝ}
    (hxy : 1 ≤ |x - y|) : starStripDifference ϑ k x y = 0 := by
  have h (w : Option ℝ) (hw : WidthValid w) : kernel ϑ w x y = 0 := by
    by_contra hn
    exact hxy.not_gt (abs_sub_lt_one_of_kernel_ne ϑ hw hn)
  unfold starStripDifference
  by_cases hx : x ∈ starStrip k
  · rw [indicator_of_mem hx, h none trivial, h _ (starStripWidth_valid k), sub_self]
  · exact indicator_of_notMem hx _

/-- Uniform annular control of the difference between the star kernel and
the fixed width on each strip. The near annulus radius also records exact
agreement of the two kernels near the singularity. -/
theorem starStripDifference_annulus (ϑ : Cutoff) :
    ∃ D η : ℝ, 0 ≤ D ∧ 0 < η ∧
      ∀ k x y, |starStripDifference ϑ k x y| ≤ D / starStripWidth k ∧
        (|x - y| < η * starStripWidth k → starStripDifference ϑ k x y = 0) ∧
        (Real.exp 1 * starStripWidth k ≤ |x - y| → starStripDifference ϑ k x y = 0) := by
  obtain ⟨M, δ, hM, hδ, hδ₁, hcap, hflat⟩ := radialCutoff_bounds ϑ
  let E := Real.exp 1
  let η := δ / E
  let D := 2 * M / (Real.pi * η)
  have hE : 0 < E := Real.exp_pos _
  have hE₁ : 1 ≤ E := Real.one_le_exp (by norm_num)
  have hη : 0 < η := div_pos hδ hE
  have hD : 0 ≤ D := by positivity
  refine ⟨D, η, hD, hη, fun k x y => ?_⟩
  let w := starStripWidth k
  let W := effectiveWidth none x y
  have hw : 0 < w := (starStripWidth_valid k).1
  have hW : 0 < W := (effectiveWidth_bounds (w := none) trivial x y).1
  have hdone (h : starStripDifference ϑ k x y = 0) :
      |starStripDifference ϑ k x y| ≤ D / w ∧
      (|x - y| < η * w → starStripDifference ϑ k x y = 0) ∧
      (E * w ≤ |x - y| → starStripDifference ϑ k x y = 0) := by
    rw [h, abs_zero]
    exact ⟨div_nonneg hD hw.le, fun _ => rfl, fun _ => rfl⟩
  by_cases hx : x ∈ starStrip k
  · by_cases hxy : |x - y| < 1
    · obtain ⟨hlo, hhi⟩ := width_ratio k hx hxy
      change w / E ≤ W at hlo
      change W ≤ E * w at hhi
      have hnorm : starStripDifference ϑ k x y =
          (ϑ.value ((x - y) / W) - ϑ.value ((x - y) / w)) / (Real.pi * (x - y)) := by
        rw [starStripDifference, indicator_of_mem hx, kernel, kernel, ← sub_div]
        rfl
      have hsmall (hh : |x - y| < η * w) : starStripDifference ϑ k x y = 0 := by
        have hδw : η * w ≤ δ * w := by
          apply mul_le_mul_of_nonneg_right _ hw.le
          exact div_le_self hδ.le hE₁
        have hδW : η * w ≤ δ * W := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hlo hδ.le
        have ha : |(x - y) / w| < δ := by
          rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw]
          exact hh.trans_le hδw
        have hb : |(x - y) / W| < δ := by
          rw [abs_div, abs_of_pos hW, div_lt_iff₀ hW]
          exact hh.trans_le hδW
        rw [hnorm, hflat _ ha, hflat _ hb, sub_self, zero_div]
      refine ⟨?_, hsmall, fun hlarge => ?_⟩
      · by_cases hh : |x - y| < η * w
        · rw [hsmall hh, abs_zero]
          exact div_nonneg hD hw.le
        · have hh' := le_of_not_gt hh
          have hne : 0 < Real.pi * (η * w) := by positivity
          rw [hnorm, abs_div, abs_mul, abs_of_pos Real.pi_pos]
          calc
            _ ≤ (2 * M) / (Real.pi * |x - y|) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              linarith [(abs_sub _ _).trans (add_le_add (hcap ((x - y) / W)) (hcap ((x - y) / w)))]
            _ ≤ (2 * M) / (Real.pi * (η * w)) :=
              div_le_div_of_nonneg_left (by positivity) hne
                (mul_le_mul_of_nonneg_left hh' Real.pi_pos.le)
            _ = D / w := by unfold D; rw [div_div, mul_assoc]
      · have ha : 1 ≤ |(x - y) / w| := by
          rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
          exact (le_mul_of_one_le_left hw.le hE₁).trans hlarge
        have hb : 1 ≤ |(x - y) / W| := by
          rw [abs_div, abs_of_pos hW, le_div_iff₀ hW, one_mul]
          exact hhi.trans hlarge
        rw [hnorm, cutoff_zero_of_abs_ge_one ϑ ha, cutoff_zero_of_abs_ge_one ϑ hb,
          sub_self, zero_div]
    · exact hdone (starStripDifference_zero_of_far ϑ (le_of_not_gt hxy))
  · exact hdone (indicator_of_notMem hx _)

/-- Both absolute Schur integrals are bounded independently of the strip.
The bound also holds after restriction to any measurable input or output set. -/
theorem starStripDifference_schur (ϑ : Cutoff) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ k x y, |starStripDifference ϑ k x y| ≤ D / starStripWidth k) ∧
      (∀ k x, (∫⁻ y, ENNReal.ofReal |starStripDifference ϑ k x y|) ≤
        ENNReal.ofReal (2 * Real.exp 1 * D)) ∧
      (∀ k y, (∫⁻ x, ENNReal.ofReal |starStripDifference ϑ k x y|) ≤
        ENNReal.ofReal (2 * Real.exp 1 * D)) := by
  obtain ⟨D, η, hD, -, h⟩ := starStripDifference_annulus ϑ
  refine ⟨D, hD, fun k x y => (h k x y).1, ?_, ?_⟩
  all_goals
    intro k
    let w := starStripWidth k
    let r := Real.exp 1 * w
    have hw : 0 < w := (starStripWidth_valid k).1
    have hr : 0 ≤ r := by positivity
    have hcalc (x : ℝ) :
        (∫⁻ y, (Icc (x - r) (x + r)).indicator
          (fun _ => ENNReal.ofReal (D / w)) y) = ENNReal.ofReal (2 * Real.exp 1 * D) := by
      rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [r]
      rw [show x + Real.exp 1 * w - (x - Real.exp 1 * w) = 2 * Real.exp 1 * w by ring]
      field_simp
  · intro x
    rw [← hcalc x]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ Icc (x - r) (x + r)
    · rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (h k x y).1
    · rw [indicator_of_notMem hy]
      change ENNReal.ofReal |starStripDifference ϑ k x y| ≤ 0
      rw [(h k x y).2.2 (by
        by_contra hn
        obtain ⟨hl, hu⟩ := abs_lt.mp (lt_of_not_ge hn)
        exact hy ⟨by linarith, by linarith⟩), abs_zero, ENNReal.ofReal_zero]
  · intro y
    rw [← hcalc y]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Icc (y - r) (y + r)
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (h k x y).1
    · rw [indicator_of_notMem hx]
      change ENNReal.ofReal |starStripDifference ϑ k x y| ≤ 0
      rw [(h k x y).2.2 (by
        by_contra hn
        obtain ⟨hl, hu⟩ := abs_lt.mp (lt_of_not_ge hn)
        exact hx ⟨by linarith, by linarith⟩), abs_zero, ENNReal.ofReal_zero]

private def stripEntryBound (ϑ : Cutoff) : ℝ :=
  (starStripDifference_schur ϑ).choose

private theorem stripEntryBound_nonneg (ϑ : Cutoff) : 0 ≤ stripEntryBound ϑ :=
  (starStripDifference_schur ϑ).choose_spec.1

/-- The same regular difference as a finite-measure kernel. -/
def starStripKernel (ϑ : Cutoff) (k : ℤ) : BoundedFibreKernel ℝ where
  value x y := (starStripDifference ϑ k x y : ℂ)
  measurable := Complex.continuous_ofReal.measurable.comp (starStripDifference_measurable ϑ k)
  bound := stripEntryBound ϑ / starStripWidth k
  bound_nonneg := div_nonneg (stripEntryBound_nonneg ϑ) (starStripWidth_valid k).1.le
  entry_le x y := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (starStripDifference_schur ϑ).choose_spec.2.1 k x y

def starStripSchurBound (ϑ : Cutoff) : ℝ := 2 * Real.exp 1 * stripEntryBound ϑ

theorem starStripSchurBound_nonneg (ϑ : Cutoff) : 0 ≤ starStripSchurBound ϑ := by
  unfold starStripSchurBound
  positivity [stripEntryBound_nonneg ϑ]

theorem starStripKernel_norm_le (ϑ : Cutoff) (k : ℤ) :
    ‖(starStripKernel ϑ k).operator (volume.restrict (starStripInput k))‖ ≤
      starStripSchurBound ϑ := by
  have hn := starStripSchurBound_nonneg ϑ
  have h := (starStripKernel ϑ k).norm_operator_le_schur (volume.restrict (starStripInput k)) hn hn
  rw [← pow_two, Real.sqrt_sq hn] at h
  apply h <;> apply Eventually.of_forall <;> intro z
  · have hz : Integrable (fun y => ‖(starStripKernel ϑ k).value z y‖)
        (volume.restrict (starStripInput k)) := by
      refine Integrable.of_bound ?_ _ (Eventually.of_forall (fun y => by simpa only [norm_norm] using (starStripKernel ϑ k).entry_le z y))
      exact ((starStripKernel ϑ k).measurable.comp
        (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
    apply (ENNReal.ofReal_le_ofReal_iff hn).mp
    rw [ofReal_integral_eq_lintegral_ofReal hz (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [starStripKernel, Complex.norm_real, Real.norm_eq_abs]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      ((starStripDifference_schur ϑ).choose_spec.2.2.1 k z)
  · have hz : Integrable (fun x => ‖(starStripKernel ϑ k).value x z‖)
        (volume.restrict (starStripInput k)) := by
      refine Integrable.of_bound ?_ _ (Eventually.of_forall (fun x => by simpa only [norm_norm] using (starStripKernel ϑ k).entry_le x z))
      exact ((starStripKernel ϑ k).measurable.comp
        (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
    apply (ENNReal.ofReal_le_ofReal_iff hn).mp
    rw [ofReal_integral_eq_lintegral_ofReal hz (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [starStripKernel, Complex.norm_real, Real.norm_eq_abs]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      ((starStripDifference_schur ϑ).choose_spec.2.2.2 k z)


end QG.Scalar.Scattering
