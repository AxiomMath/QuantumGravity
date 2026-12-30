import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCofinalVisitSelection
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPeakDeficit

/-! The near-peak score on the assembled opening table, with the excluded
weight charged at the actual collection date. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Witness
open QG.Canonical.BH (sourceEnd startTime)
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table arrive oneCollection translatedOrbit)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical Topology

namespace QG.Scalar.Evaporation.TerminalPeakOrbit

open QG.Scalar.Microscopic PhysicalStationaryOpening PhysicalCutCenter PhysicalShiftedWindow
open AutonomousMomentTransport (StationaryDomain)
open SortedCountDates (StationaryMargins)
open TerminalOldScore (scores)
open TerminalPeakDeficit TerminalWalkCalibration
open private oldAverage_keyConstant from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedScore

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}

section ColumnTail

variable {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {P : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart P} {N : Link P L}

/-- When each fitted key keeps its entire old spectrum, the omitted
column weight is exactly the bare weight of the excluded keys. -/
theorem oldColumnTail_visitRetained_eq (Z : Sorted N Occ i h) (S : ℕ → CompactDesign)
    (radius b m cap : ℝ) :
    oldColumnTail Z (fun a _ => VisitRetained T i R (S a.val.1) radius b m cap a) =
      ∑ a ∈ Z.settings \ dyadVisitRetainedKeys Z S radius b m cap, Z.bareWeight a := by
  rw [oldColumnTail, oldAverage_keyConstant]
  have hfilter : Z.settings \ dyadVisitRetainedKeys Z S radius b m cap =
      Z.settings.filter (fun a => ¬VisitRetained T i R (S a.val.1) radius b m cap a) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_dyadVisitRetainedKeys]
    tauto
  rw [hfilter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases ha : VisitRetained T i R (S a.val.1) radius b m cap a <;> simp [ha]

end ColumnTail

section Cofinal

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (a : Live B) (L : LivePartnerLayout B.clock.s a.val),
    RoundedContact B a L k (D k) → Prop}

/-- On the selected stationary opening family, the arrival and source
losses transported to the actual collection date pay for unfitted keys.
The remaining score error comes from the two slope tests, the fitted
window tolerance and the collection deficit. -/
theorem exists_roundedTail_cofinalPeakOrbit (i : Bool) {maxTime : ℝ}
    (hmax₀ : 0 < maxTime) (hmax : pageDate B.pair F i - sourceEnd B.pair i < maxTime)
    (hmesh : mesh B.clock.s) (tolerance : ℕ → ℝ) (hpos : ∀ k, 0 < tolerance k)
    (htolerance : Tendsto tolerance atTop (𝓝 0))
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept)
      (_ : CofinalVisitReady C A maxTime hmax₀),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ),
        ∀ (defaults : EarlyRoundedDefaults A)
          {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
          (hfloor : charts.floor ≤ B.clock.s.floor),
        let T := (A.family defaults charts copy hfloor).table
        ∀ {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
          {Y : Body.Assignment f p} {P : Placement Y T}
          {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart P} {N : Link P L},
        R₀ ≤ R → ∀ (Z : Sorted N Occ i h) (y : ℝ),
        |y - pageDate B.pair F i| ≤ C.radius →
        ∀ {sourceLoss arrivalLoss orbitError : ℝ},
          arrive (T := T) Occ i h arrivalLoss C.arrivalTolerance →
          1 - sourceLoss ≤ (B.Y.μ (startTime B R) (visitBareLaunch Occ i h)).real
            (PhysicalArrival.sourceLabels B i R C.totalTolerance) →
          0 ≤ orbitError → startTime B R ≤ Z.col →
          translatedOrbit P Occ i h Z.col orbitError 0 (ket 0) →
        ∀ {εcol δ Ccol : ℝ}, oneCollection Z εcol δ Ccol →
        ∀ {a b u loss : ℝ}, 0 < u → 0 < a + b →
          (a + b) * u ≤ (2 * R ^ (1 / 10 : ℝ) + 10) / R →
          (-a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * u) -
            clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) →
          (a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * (-u)) -
            clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) →
          |(scores Z).prob y - b / (a + b)| ≤
            loss / (u * (a + b)) +
              2 * (ε + (Real.sqrt (sourceLoss + arrivalLoss) + orbitError) ^ 2) + 3 * δ := by
  obtain ⟨C, A, ready, hA, hpeak⟩ :=
    exists_roundedTail_cofinalRetainedPeak i hmax₀ hmax hmesh tolerance hpos htolerance joint supply
  refine ⟨C, A, ready, hA, fun ε hε => ?_⟩
  obtain ⟨Rpeak, hRpeak, hpeak⟩ := hpeak ε hε
  obtain ⟨Rcalendar, hcalendar⟩ := eventually_atTop.mp C.calendar
  refine ⟨max Rpeak (max Rcalendar (4 * r ready.dyadFloor)),
    hRpeak.trans_le (le_max_left _ _), ?_⟩
  intro defaults copies charts copy hfloor T R r₀ p Y P Occ h L N hR Z y hy
    sourceLoss arrivalLoss orbitError harrive hsource herr htime horbit εcol δ Ccol hcollection
    a b u loss hu hab hwidth hplus hminus
  let W := A.family defaults charts copy hfloor
  let S (j : ℕ) := fixedStageCompactDesign (A.stage j) maxTime hmax₀
  let K := dyadVisitRetainedKeys Z S C.radius C.b C.m C.cap
  let fitted (k : Live B) := VisitRetained T i R (S k.val.1) C.radius C.b C.m C.cap k
  have hRP : Rpeak ≤ R := (le_max_left _ _).trans hR
  have hRpos : 0 < R := hRpeak.trans_le hRP
  have hready (k : Live B) (hk : k ∈ Z.settings) : ready.dyadFloor ≤ k.val.1 := by
    by_contra! hlt
    have hactive : R / 4 ≤ r k.val.1 := (Z.active k hk).2.1.1
    have hdyad : r k.val.1 < r ready.dyadFloor := pow_lt_pow_right₀ (by norm_num) hlt
    have hfloorR : 4 * r ready.dyadFloor ≤ R :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    linarith only [hactive, hdyad, hfloorR]
  have hlaunch : visitLaunchWeight L Occ i h (Z.settings \ K) ≤ sourceLoss + arrivalLoss := by
    refine dyadVisitLaunchWeight_excluded_le_of_arrive Z S C.radius C.b C.m C.cap
      harrive hsource C.totalTolerance_le (C.b_pos.le.trans C.b_lt_m.le)
      (hcalendar R (((le_max_left _ _).trans (le_max_right _ _)).trans hR))
      C.clock_margin C.upper_entry C.lower_entry ?_
    intro k hk htotal hentry
    have hm : (T.atKey k).d = (A.inputs k (ready.tail_floor.trans (hready k hk))).d := by
      change (W.atKey k).d = _
      rw [A.family_atKey defaults charts copy hfloor k (ready.tail_floor.trans (hready k hk))]
    exact ready.measuredDesign k (hready k hk) T hRpos htotal hentry hm
  have htail : oldColumnTail Z (fun k _ => fitted k) ≤
      (Real.sqrt (sourceLoss + arrivalLoss) + orbitError) ^ 2 := by
    rw [show oldColumnTail Z (fun k _ => fitted k) = ∑ k ∈ Z.settings \ K, Z.bareWeight k from
      oldColumnTail_visitRetained_eq Z S C.radius C.b C.m C.cap]
    exact dyadVisitRetained_bareWeight_le Z S C.radius C.b C.m C.cap herr htime horbit hlaunch
  have hdomain (k : Live B) : StationaryDomain (T.atKey k).d :=
    stationaryOpening_domain W k
      ((mul_nonneg (by norm_num) (by unfold r; positivity)).trans k.property.2.1.1)
  have hmargins (k : Live B) : StationaryMargins (T := T) k :=
    ⟨(W.atKey k).thresholdGap, Or.inr (Or.inl (W.atKey k).entryBand)⟩
  have hscore := hpeak hRP Z y hy (fun _ _ => True) (fun k _ _ => hdomain k)
    (fun k _ _ => hmargins k) hcollection hu hab hwidth hplus hminus
  simp only [true_and] at hscore
  have hmass : oldColumnMass Z (fun k _ => fitted k) ≤ 1 :=
    (oldColumnMass_le_total Z _).trans (retained_bareWeight_sum_le_one Z Z.settings)
  have hweighted : ε * oldColumnMass Z (fun k _ => fitted k) ≤ ε :=
    mul_le_of_le_one_right hε.le hmass
  exact hscore.trans (by linarith only [hweighted, htail])

end Cofinal

end QG.Scalar.Evaporation.TerminalPeakOrbit
