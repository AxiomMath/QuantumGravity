import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedGaussian
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountDates

/-! The near-peak slope bound on the actual retained score law. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table stepAt)
open scoped Classical ENNReal NNReal

namespace QG.Scalar.Evaporation.TerminalRetainedPeak

open QG.Scalar.Microscopic.PhysicalCutCenter (retained_bareWeight_sum_le_one)
open AutonomousMomentTransport (StationaryDomain walkMeasure)
open TerminalOldScore (bareEigenvalue scores)
open TerminalWalkCalibration TerminalWalkScore
open SortedCountDates (StationaryMargins)
open private oldColumnLaw walkScoreMeasure_apply from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration
open private walkMeasure_integrable from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {P : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart P} {N : Link P L}
  (Z : Sorted N Occ i h) (y : ℝ)

private theorem walkScoreMeasure_finite : IsFiniteMeasure (walkScoreMeasure Z y) := by
  let ν (k : Live B) : Measure ℝ := if 0 < Z.bareWeight k then
    ∑ j : Fin (T.atKey k).orient, Real.toNNReal (Z.bareWeight k * bareEigenvalue Z k j) •
      (oldColumnLaw Z y k j : Measure ℝ) else 0
  let (k : Live B) : IsFiniteMeasure (ν k) := by unfold ν; split <;> infer_instance
  change IsFiniteMeasure (∑ k ∈ Z.settings, ν k)
  infer_instance

/-- The retained score law has a finite first moment once the positive
settings have the stationary band margins of the installed walk. -/
theorem walkScoreMeasure_integrable
    (hMargins : ∀ k ∈ Z.settings, 0 < Z.bareWeight k → StationaryMargins (T := T) k) :
    Integrable id (walkScoreMeasure Z y) := by
  unfold walkScoreMeasure
  apply integrable_finsetSum_measure.mpr
  intro k hk
  by_cases hweight : 0 < Z.bareWeight k
  · rw [ite_eq_left hweight]
    apply integrable_finsetSum_measure.mpr
    intro j _
    apply Integrable.smul_measure_nnreal
    let W := T.atKey k
    let n := stepAt W R (QG.Canonical.BH.origin B.Y i R) y
    let X (w : WordPath n) := centeredScore W.gates n W.initial R 0 w -
      Real.log (bareEigenvalue Z k j) / R
    have hm := hMargins k hk hweight
    have hmass : 0 ≤ k.val.2.1 :=
      (mul_nonneg (by norm_num) (by unfold r; positivity)).trans k.property.2.1.1
    let domain : StationaryDomain W.d :=
      ⟨opening_slot_spacing_pos k W, hmass, hm.gap⟩
    let : MeasurableSpace (WordPath n) := ⊤
    change Integrable id (Measure.map X (walkMeasure W.gates n W.initial))
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_from_top.aemeasurable).2
      (walkMeasure_integrable domain W.gates n W.initial hm.initial X)
  · rw [ite_eq_right hweight]
    exact integrable_zero_measure

/-- The two slope tests calibrate the original canonical score on a
retained list. Its missing bare weight is charged once. -/
theorem originalScore_nearPeak_error_of_retained_window (hR : 0 < R)
    (hXi : Integrable id (walkScoreMeasure Z y))
    {a b u loss width tie : ℝ} (hu : 0 < u) (hab : 0 < a + b)
    (hwidth : (a + b) * u ≤ width)
    (hwindow : (walkScoreMeasure Z y).real (Icc (-width) width) ≤ tie)
    (hplus : -a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * u) -
      clippedMean (walkScoreMeasure Z y) id 0 ≤ loss)
    (hminus : a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * (-u)) -
      clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) :
    |(scores Z).prob y - b / (a + b)| ≤
      loss / (u * (a + b)) + 2 * tie + (1 - ∑ k ∈ Z.settings, Z.bareWeight k) := by
  let μ := walkScoreMeasure Z y
  let : IsFiniteMeasure μ := walkScoreMeasure_finite Z y
  let missing := 1 - ∑ k ∈ Z.settings, Z.bareWeight k
  have hmissing : 0 ≤ missing := sub_nonneg.mpr (retained_bareWeight_sum_le_one Z Z.settings)
  have htotal : μ.real univ = ∑ k ∈ Z.settings, Z.bareWeight k := by
    rw [show μ = walkScoreMeasure Z y from rfl, walkScoreMeasure_apply, ← oldAverage_one Z]
    congr 1
    funext k j
    simp [measureReal_def]
  have hw₀ : 0 ≤ width := (mul_pos hab hu).le.trans hwidth
  let t := 1 + width
  let ν := μ + missing.toNNReal • Measure.dirac t
  have hν (S : Set ℝ) (hS : MeasurableSet S) :
      ν.real S = μ.real S + if t ∈ S then missing else 0 := by
    rw [show ν = μ + missing.toNNReal • Measure.dirac t from rfl,
      measureReal_add_apply, measureReal_nnreal_smul_apply, Real.coe_toNNReal _ hmissing,
      measureReal_def (μ := Measure.dirac t), Measure.dirac_apply' _ hS]
    by_cases ht : t ∈ S <;> simp [ht]
  let : IsProbabilityMeasure ν := by
    refine ⟨(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp ?_⟩
    rw [← measureReal_def, hν univ MeasurableSet.univ, ite_eq_left (mem_univ _), htotal,
      ENNReal.toReal_one]
    exact add_sub_cancel _ _
  have hνi : Integrable id ν :=
    hXi.add_measure (integrable_dirac (by simp)).smul_measure_nnreal
  have hclip (q : ℝ) (hq : -width ≤ q) : clippedMean ν id q = clippedMean μ id q := by
    let g (z : ℝ) := min (z + q) 0
    have hg : Integrable g μ := by
      have hshift : Integrable (fun z : ℝ => z + q) μ := hXi.add (integrable_const q)
      have hgmeas : Continuous g := by unfold g; fun_prop
      apply hshift.abs.mono' hgmeas.aestronglyMeasurable
      filter_upwards with z
      change ‖min (z + q) 0‖ ≤ |z + q|
      by_cases hz : z + q ≤ 0
      · rw [min_eq_left hz, Real.norm_eq_abs]
      · rw [min_eq_right (le_of_not_ge hz), norm_zero]
        exact abs_nonneg _
    change (∫ z, g z ∂(μ + missing.toNNReal • Measure.dirac t)) = _
    rw [integral_add_measure hg (integrable_dirac (by simp)).smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_dirac,
      show g t = 0 from min_eq_right (by dsimp [t]; linarith only [hq]), smul_zero, add_zero]
    rfl
  have hsame (S : Set ℝ) (hS : MeasurableSet S) (hsub : S ⊆ Icc (-width) width) :
      ν.real S ≤ tie := by
    rw [hν S hS, ite_eq_right (fun ht => (not_le_of_gt (show width < t by dsimp [t]; linarith))
      (hsub ht).2), add_zero]
    exact (measureReal_mono hsub).trans hwindow
  have hsmall : ν.real {z : ℝ | |id z| ≤ (a + b) * u} ≤ tie := by
    apply hsame _ (measurableSet_le (by fun_prop) measurable_const)
    exact fun z hz => abs_le.mp ((show |z| ≤ (a + b) * u from hz).trans hwidth)
  have hatom : ν.real {z : ℝ | id z = 0} ≤ tie := by
    apply hsame _ (measurableSet_eq : MeasurableSet {z : ℝ | z = 0})
    intro z hz
    change z = 0 at hz
    subst z
    exact ⟨neg_nonpos.mpr hw₀, hw₀⟩
  have hnear := strict_nearPeak_error (loss := loss) ν id measurable_id hνi hu hab hsmall hatom
    (by rw [hclip _ (by linarith only [hw₀, mul_pos hab hu]), hclip _ (by linarith only [hw₀])]
        exact hplus)
    (by rw [hclip _ (by rw [mul_neg]; linarith only [hwidth]), hclip _ (by linarith only [hw₀])]
        exact hminus)
  change |ν.real (Ioi 0) - b / (a + b)| ≤ _ at hnear
  have hStrict : ν.real (Ioi 0) = μ.real (Ioi 0) + missing := by
    rw [hν _ measurableSet_Ioi, ite_eq_left (show t ∈ Ioi (0 : ℝ) by change 0 < 1 + width; linarith only [hw₀])]
  have hdiff : |μ.real (Ioi 0) - ν.real (Ioi 0)| = missing := by
    rw [hStrict, show μ.real (Ioi 0) - (μ.real (Ioi 0) + missing) = -missing by ring,
      abs_neg, abs_of_nonneg hmissing]
  rw [scores_prob_eq_walkProb, walkProb_eq_walkScoreMeasure Z y hR]
  change |μ.real (Ioi 0) - b / (a + b)| ≤ loss / (u * (a + b)) + 2 * tie + missing
  exact (abs_sub_le _ (ν.real (Ioi 0)) _).trans (by linarith only [hdiff, hnear])

end QG.Scalar.Evaporation.TerminalRetainedPeak
