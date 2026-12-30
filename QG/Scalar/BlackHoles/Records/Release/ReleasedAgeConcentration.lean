import QG.Scalar.BlackHoles.Records.Release.ReleasedWorkingAge

/-! The upper working-age omission in terms of the actual recovered clock
shift and mass of the admitted line. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven
open QG.Canonical.BH.Driven QG.Canonical.ReleasedColumn QG.Scalar.Barriers

namespace QG.Scalar.Records

open private releaseMass_measurable from QG.Scalar.BlackHoles.Records.Release.ReleasedWorkingAge

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}

/-- The physical mass includes the prompt subtraction on the attached tag. -/
def releaseLowMass (a : ℝ) : Set ReleaseIndex :=
  {z | M z.1.1 < a}

/-- In release coordinates the recovered clock shift is (t-u). -/
def releaseShiftTail (t anchor width : ℝ) : Set ReleaseIndex :=
  {z | width < |t - z.2.1 - anchor|}

theorem measurableSet_releaseLowMass (a : ℝ) : MeasurableSet (releaseLowMass a) :=
  measurableSet_lt releaseMass_measurable measurable_const

theorem measurableSet_releaseShiftTail (t anchor width : ℝ) :
    MeasurableSet (releaseShiftTail t anchor width) :=
  measurableSet_lt measurable_const
    (((measurable_const.sub (measurable_fst.comp measurable_snd)).sub measurable_const).abs)

/-- A sufficiently large rounded total still exceeds the mass threshold
after the original prompt subtraction. -/
theorem releaseLowMass_subset_lowTotal {R : ℝ} (hR : 0 < R) :
    releaseLowMass (9 * R / 10) ⊆ {z | BH.total z.1.1 < 24 * R / 25} := by
  intro z hz
  by_contra h
  have ht : 24 * R / 25 ≤ BH.total z.1.1 := le_of_not_gt h
  have hp : (15 / 16 : ℝ) ≤ 1 - prompt z.1.1 := by
    have hp₀ : prompt z.1.1 ≤ 1 / 16 := min_le_right _ _
    linarith
  have htotal : 0 ≤ BH.total z.1.1 := (show 0 ≤ 24 * R / 25 by positivity).trans ht
  have hmul := mul_le_mul ht hp (by norm_num : (0 : ℝ) ≤ 15 / 16) htotal
  change M z.1.1 < 9 * R / 10 at hz
  unfold M at hz
  apply hz.not_ge
  calc
    9 * R / 10 = (24 * R / 25) * (15 / 16) := by ring
    _ ≤ _ := hmul

/-- Past the last working age, either the measured mass is too small
or the recovered shift is outside its interval around the clock anchor. -/
theorem releaseLateAges_subset_mass_or_shift {a t anchor width : ℝ} (ha : 0 < a)
    (hwindow : t - anchor + width ≤ a * (200 * a ^ 2 + 2)) :
    releaseLateAges ⊆ releaseLowMass a ∪ releaseShiftTail t anchor width := by
  intro z hz
  by_contra h
  have hm : a ≤ M z.1.1 := le_of_not_gt (fun h' => h (Or.inl h'))
  have ht : |t - z.2.1 - anchor| ≤ width := le_of_not_gt (fun h' => h (Or.inr h'))
  have hu : z.2.1 ≤ t - anchor + width := by
    linarith [(abs_le.mp ht).1]
  have hLate : (200 * (M z.1.1) ^ 2 + 2) * M z.1.1 < z.2.1 := by
    apply (lt_div_iff₀ (ha.trans_le hm)).mp
    exact hz
  have hUpper : a * (200 * a ^ 2 + 2) ≤ (200 * (M z.1.1) ^ 2 + 2) * M z.1.1 := by
    rw [mul_comm (200 * (M z.1.1) ^ 2 + 2)]
    have hm₀ : 0 ≤ M z.1.1 := ha.le.trans hm
    gcongr
  exact hLate.not_ge (hu.trans (hwindow.trans hUpper))

/-- At the installed load, a mass of at least (0.9R) and a recovered
shift within (R^3) of a nonnegative anchor suffice for the working upper age. -/
theorem releaseLateAges_subset_load {R anchor width : ℝ} (hR : 0 < R)
    (hanchor : 0 ≤ anchor) (hwidth : width ≤ R ^ 3) :
    releaseLateAges ⊆ releaseLowMass (9 * R / 10) ∪
      releaseShiftTail (loadTime R) anchor width := by
  apply releaseLateAges_subset_mass_or_shift (by positivity)
  calc
    _ ≤ 121 * R ^ 3 := by unfold loadTime; linarith
    _ ≤ _ := by nlinarith only [hR.le, pow_nonneg hR.le 3]

/-- Both source errors are evaluated on the same placement law. The
released isometry and the subsequent Fourier analysis add no cost to
this upper-age estimate. -/
theorem arrivalReleasedSection_lateAge_le_source_tails (I : QG.Canonical.BH.Inputs B)
    (R : ℝ) (hR : 0 < R) (v : x.H.E)
    {anchor width : ℝ} (hanchor : 0 ≤ anchor) (hwidth : width ≤ R ^ 3) :
    let ν := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
    let g := arrivalReleasedSection I R hR (loadTime R) v
    let source := incidentTransferInput I R (loadTime R) v
    (∫⁻ z in releaseLateAges, ENNReal.ofReal (‖g z‖ ^ 2) ∂ν) ≤
      (∫⁻ z in releaseLowMass (9 * R / 10), ENNReal.ofReal (‖source z‖ ^ 2) ∂ν) +
      (∫⁻ z in releaseShiftTail (loadTime R) anchor width,
        ENNReal.ofReal (‖source z‖ ^ 2) ∂ν) := by
  simp only [arrivalReleasedSection, LinearIsometry.norm_map]
  exact (lintegral_mono_set (releaseLateAges_subset_load hR hanchor hwidth)).trans
    (lintegral_union_le _ _ _)

end QG.Scalar.Records
