import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalPeakCoverage

/-! Compact-fit loss is charged in the original bare mixture. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Live Table Placement Chart Link Sorted)
open scoped Classical NNReal

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open QG.Scalar.Evaporation TerminalWalkCalibration TerminalWalkScore
open TerminalOldScore (bareEigenvalue gramEigenvalue gramEigenvalue_sum scores)
open private oldAverage_abs_sub_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}
  (Z : Sorted N A i h)

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

private theorem thresholdProbability_mem_Icc {s : IdleLaw.Setting} {d : Mesh s}
    (g : Gates F d) (n m : ℕ) (b : ℝ) :
    thresholdProbability g n m b ∈ Icc (0 : ℝ) 1 := by
  let : MeasurableSpace (WordPath n) := ⊤
  let μ := (walkLaw g n m).toMeasure
  change μ.real (thresholdEvent g n m b) ∈ Icc (0 : ℝ) 1
  exact ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans_eq (by simp [μ, measureReal_def])⟩

private theorem oldAverage_keyConstant (e : Live B → ℝ) :
    oldAverage Z (fun a _ => e a) = ∑ a ∈ Z.settings, Z.bareWeight a * e a := by
  unfold oldAverage
  apply Finset.sum_congr rfl
  intro a _
  by_cases hw : 0 < Z.bareWeight a
  · rw [ite_eq_left hw, ← Finset.sum_mul]
    have he : ∑ j, bareEigenvalue Z a j = 1 := by
      unfold bareEigenvalue
      rw [← Finset.sum_div]
      exact ((congrArg (fun x : ℝ => x / Z.bareWeight a)
        (gramEigenvalue_sum (H := QG.Canonical.OldSpectrum.carrier x.H) (Z.bareOld a))).trans
        (div_self hw.ne'))
    rw [he, one_mul]
  · have hnonneg : 0 ≤ Z.bareWeight a := by rw [Z.bareWeight_eq]; positivity
    rw [ite_eq_right hw, le_antisymm (le_of_not_gt hw) hnonneg, zero_mul]

/-- A bound on the excluded opened bare column at the collection date
pays the excluded weight of the exact registered score. -/
theorem excluded_bareWeight_le_opened (K : Finset (Live B)) :
    (∑ a ∈ Z.settings \ K, Z.bareWeight a) ≤
      ∑ a ∈ Z.settings \ K, ‖QG.Canonical.BH.IdleLaw.opened N A i h a Z.col (ket 0)‖ ^ 2 :=
  Finset.sum_le_sum fun a _ => Z.bareWeight_le a

/-- A retained comparison incurs each key's own Gaussian error. Dropping
the remaining keys from the Gaussian prediction costs at most their
original bare weight, with no renormalization. -/
theorem scores_prob_retainedGaussian_error (y : ℝ) (K : Finset (Live B)) (hK : K ⊆ Z.settings)
    (center : Live B → ℝ) (variance : Live B → ℝ≥0) (error : Live B → ℝ)
    (hM : ∀ a ∈ K, 0 < Z.bareWeight a → 0 < a.val.2.1)
    (hG : ∀ a ∈ K, 0 < Z.bareWeight a →
      let P := T.atKey a
      let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
      GaussianComparison (observableLaw P.gates n P.initial
        (centeredScore P.gates n P.initial a.val.2.1 (center a))) (variance a) (error a)) :
    |(scores Z).prob y - oldAverage Z (fun a j => if a ∈ K then
      1 - cdf (gaussianReal 0 (variance a))
        (Real.log (bareEigenvalue Z a j) / a.val.2.1 - center a) else 0)| ≤
      (∑ a ∈ K, Z.bareWeight a * error a) + ∑ a ∈ Z.settings \ K, Z.bareWeight a := by
  rw [scores_prob_eq_walkProb]
  let bound (a : Live B) := if a ∈ K then error a else 1
  have he : (∑ a ∈ Z.settings, Z.bareWeight a * bound a) =
      (∑ a ∈ K, Z.bareWeight a * error a) + ∑ a ∈ Z.settings \ K, Z.bareWeight a := by
    calc
      _ = (∑ a ∈ K, Z.bareWeight a * bound a) +
          ∑ a ∈ Z.settings \ K, Z.bareWeight a * bound a := by
        rw [add_comm, Finset.sum_sdiff hK]
      _ = _ := by
        congr 1
        · exact Finset.sum_congr rfl fun a ha => by simp only [bound, ite_eq_left ha]
        · exact Finset.sum_congr rfl fun a ha => by
            simp only [bound, ite_eq_right (Finset.mem_sdiff.mp ha).2, mul_one]
  rw [← he, ← oldAverage_keyConstant Z bound]
  change |oldAverage Z (fun a j => thresholdProbability (T.atKey a).gates
    (stepAt (T.atKey a) R (QG.Canonical.BH.origin B.Y i R) y)
    (T.atKey a).initial (-Real.log (bareEigenvalue Z a j))) - _| ≤ _
  apply oldAverage_abs_sub_le
  intro a _ hw j
  by_cases ha : a ∈ K
  · have hscore := score_gaussian_error (T.atKey a) _ _ (hM a ha hw) (center a) (hG a ha hw)
      (-Real.log (bareEigenvalue Z a j))
    simpa only [ha, ite_true, bound, ← score_eq_probability, neg_neg] using hscore
  · simp only [bound, ite_eq_right ha, sub_zero]
    have hp := thresholdProbability_mem_Icc (T.atKey a).gates
      (stepAt (T.atKey a) R (QG.Canonical.BH.origin B.Y i R) y)
      (T.atKey a).initial (-Real.log (bareEigenvalue Z a j))
    simpa only [abs_of_nonneg hp.1] using hp.2

end QG.Scalar.Microscopic.PhysicalCutCenter
