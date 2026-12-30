import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalIdealSection
import QG.Scalar.BlackHoles.Evaporation.Observations.Collection
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalTerminalWindowDecay
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRetainedPeak

/-! The bare score loses only the collection failure and the reached-section error. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Witness
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table oneCollection)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical Topology

namespace QG.Scalar.Evaporation.TerminalPeakDeficit

open TerminalRetainedPeak TerminalWalkCalibration
open TerminalOldScore (scores)
open SortedCountDates (StationaryMargins)

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {P : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart P} {N : Link P L}

private theorem bareLetter_norm : ‖ket (0 : Fin 3)‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0

/-- The failure projection and the joint squared distance to the
canonical ideal section control the original bare-mass deficit. -/
theorem bareWeight_deficit_le (Z : Sorted N Occ i h) :
    1 - (∑ s ∈ Z.settings, Z.bareWeight s) ≤
      ‖(1 - ∑ s ∈ Z.settings, Z.seen s) (Z.state (ket 0))‖ ^ 2 +
      2 * Real.sqrt (∑ s ∈ Z.settings,
        ‖Z.view s (Z.state (ket 0)) - terminalIdeal_section (i := i) N h s Z.col (ket 0)‖ ^ 2) := by
  let u := ket (0 : Fin 3)
  let reached (s : Live B) := Z.view s (Z.state u)
  let ideal (s : Live B) := terminalIdeal_section (i := i) N h s Z.col u
  let e (s : Live B) := ‖reached s - ideal s‖
  have hbare (s : Live B) : ‖ideal s‖ ^ 2 = Z.bareWeight s := by
    rw [show ideal s = terminalIdeal_section (i := i) N h s Z.col u from rfl,
      terminalIdeal_section_norm_sq, Z.bareWeight_eq]
  have hreach (s : Live B) : ‖reached s‖ ^ 2 = Z.weight s u := by
    unfold QG.Canonical.BH.IdleLaw.Sorted.weight QG.Canonical.BH.IdleLaw.Sorted.branch
    rw [Z.norm]
  have hpartition := collection_setting_complement Z u bareLetter_norm
  have hunit : (∑ s ∈ Z.settings, ‖reached s‖ ^ 2) ≤ 1 := by
    simp only [hreach]
    linarith only [hpartition, sq_nonneg ‖(1 - ∑ s ∈ Z.settings, Z.seen s) (Z.state u)‖]
  have hcross := (Real.sum_mul_le_sqrt_mul_sqrt Z.settings (fun s => ‖reached s‖) e).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hunit))
  have hdiff : (∑ s ∈ Z.settings, (‖reached s‖ ^ 2 - ‖ideal s‖ ^ 2)) ≤
      2 * Real.sqrt (∑ s ∈ Z.settings, e s ^ 2) := by
    calc
      _ ≤ ∑ s ∈ Z.settings, 2 * (‖reached s‖ * e s) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hn : ‖reached s‖ - ‖ideal s‖ ≤ e s := norm_sub_norm_le _ _
        have h := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * ‖reached s‖)
        nlinarith only [h, sq_nonneg (‖reached s‖ - ‖ideal s‖)]
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcross (by norm_num)
  rw [Finset.sum_sub_distrib] at hdiff
  simp only [hbare, hreach] at hdiff
  change 1 - (∑ s ∈ Z.settings, Z.bareWeight s) ≤
    ‖(1 - ∑ s ∈ Z.settings, Z.seen s) (Z.state u)‖ ^ 2 +
      2 * Real.sqrt (∑ s ∈ Z.settings, e s ^ 2)
  linarith only [hpartition, hdiff]

/-- Use the same failure and ideal sections supplied by the canonical
collection clause, with no separate mass hypothesis. -/
theorem bareWeight_deficit_le_of_collection (Z : Sorted N Occ i h)
    {ε δ C : ℝ} (hcollection : oneCollection Z ε δ C) :
    1 - (∑ s ∈ Z.settings, Z.bareWeight s) ≤ 3 * δ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcoverage⟩ := hcollection
  let u := ket (0 : Fin 3)
  obtain ⟨hretain, sections, hsections, hbudget⟩ := hcoverage u bareLetter_norm
  have hpartition := collection_setting_complement Z u bareLetter_norm
  have hfail : ‖(1 - ∑ s ∈ Z.settings, Z.seen s) (Z.state u)‖ ^ 2 ≤ δ := by
    linarith only [hretain, hpartition]
  have hδ : 0 ≤ δ := (sq_nonneg _).trans hfail
  have hsame (s : Live B) (hs : s ∈ Z.settings) :
      terminalIdeal_section (i := i) N h s Z.col u = sections s :=
    Lp.ext (Filter.EventuallyEq.trans (terminalIdeal_section_ae (i := i) N h s Z.col u)
      (Filter.EventuallyEq.symm (hsections s hs)))
  have hbudget' : (∑ s ∈ Z.settings,
      ‖Z.view s (Z.state u) - terminalIdeal_section (i := i) N h s Z.col u‖ ^ 2) ≤ δ ^ 2 := by
    refine le_trans (le_of_eq ?_) hbudget
    exact Finset.sum_congr rfl fun s hs => by rw [hsame s hs]
  have hroot := (Real.sqrt_le_sqrt hbudget').trans_eq (Real.sqrt_sq hδ)
  change Real.sqrt (∑ s ∈ Z.settings, ‖Z.view s (Z.state (ket 0)) -
    terminalIdeal_section (i := i) N h s Z.col (ket 0)‖ ^ 2) ≤ δ at hroot
  linarith only [bareWeight_deficit_le Z, hfail, hroot]

section Cofinal

open QG.Scalar.Microscopic PhysicalStationaryOpening PhysicalCutCenter PhysicalShiftedWindow
open AutonomousMomentTransport (StationaryDomain)

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (a : Live B) (L : LivePartnerLayout B.clock.s a.val),
    RoundedContact B a L k (D k) → Prop}

/-- Select the original cofinal window once. On every matching collected
read, the two entropy slope tests give the near-peak score with the
original excluded-column weight and the physical collection deficit. -/
theorem exists_roundedTail_cofinalRetainedPeak (i : Bool) {maxTime : ℝ}
    (hmax₀ : 0 < maxTime) (hmax : pageDate B.pair F i - QG.Canonical.BH.sourceEnd B.pair i < maxTime)
    (hmesh : mesh B.clock.s) (tolerance : ℕ → ℝ) (hpos : ∀ k, 0 < tolerance k)
    (htolerance : Tendsto tolerance atTop (𝓝 0))
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept)
      (_ : CofinalVisitReady C A maxTime hmax₀),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ),
        ∀ {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
          {Y : Body.Assignment f p} {T : Table B} {P : Placement Y T}
          {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart P} {N : Link P L},
        R₀ ≤ R → ∀ (Z : Sorted N Occ i h) (y : ℝ),
        |y - pageDate B.pair F i| ≤ C.radius →
        ∀ (retain : ∀ a : Live B, Fin (T.atKey a).orient → Prop),
        let fitted (a : Live B) := VisitRetained T i R (fixedStageCompactDesign (A.stage a.val.1)
          maxTime hmax₀) C.radius C.b C.m C.cap a
        (∀ a ∈ Z.settings, fitted a → StationaryDomain (T.atKey a).d) →
        let keep (a : Live B) (j : Fin (T.atKey a).orient) := retain a j ∧ fitted a
        let width := (2 * R ^ (1 / 10 : ℝ) + 10) / R
        (∀ a ∈ Z.settings, 0 < Z.bareWeight a → StationaryMargins (T := T) a) →
        ∀ {εcol δ Ccol : ℝ}, oneCollection Z εcol δ Ccol →
        ∀ {a b u loss : ℝ}, 0 < u → 0 < a + b → (a + b) * u ≤ width →
        (-a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * u) -
          clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) →
        (a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * (-u)) -
          clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) →
        |(scores Z).prob y - b / (a + b)| ≤
          loss / (u * (a + b)) + 2 * (ε * oldColumnMass Z keep + oldColumnTail Z keep) + 3 * δ := by
  obtain ⟨C, A, ready, hA, hwindow⟩ :=
    PhysicalTerminalPrefix.exists_roundedTail_cofinalWalkScoreWindow i hmax₀ hmax hmesh
      tolerance hpos htolerance joint supply
  refine ⟨C, A, ready, hA, fun ε hε => ?_⟩
  obtain ⟨R₀, hR₀, hwindow⟩ := hwindow ε hε
  refine ⟨R₀, hR₀, ?_⟩
  intro R r₀ p Y T P Occ h L N hR Z y hy retain fitted hdomain keep width hmargins
    εcol δ Ccol hcollection a b u loss hu hab hwidth hplus hminus
  have htie : (walkScoreMeasure Z y).real (Icc (-width) width) ≤
      ε * oldColumnMass Z keep + oldColumnTail Z keep := by
    simpa only [zero_sub, zero_add] using hwindow hR Z y 0 hy retain hdomain
  refine (originalScore_nearPeak_error_of_retained_window Z y (hR₀.trans_le hR)
    (walkScoreMeasure_integrable Z y hmargins) hu hab hwidth htie hplus hminus).trans ?_
  exact add_le_add_right (bareWeight_deficit_le_of_collection Z hcollection) _

end Cofinal

end QG.Scalar.Evaporation.TerminalPeakDeficit
