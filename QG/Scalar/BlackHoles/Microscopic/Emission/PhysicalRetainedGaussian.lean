import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalUniformVisitGaussian
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedPage

/-! Gaussian comparison with the original bare weights at the Page visit. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.RecordTape QG.Recognition QG.Witness
open QG.Canonical.BH (origin sourceEnd startTime)
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table Opening translatedOrbit)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical NNReal

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open QG.Scalar.Evaporation AutonomousMomentTransport AutonomousScoreLimit TerminalWalkCalibration
open TerminalOldScore (bareEigenvalue scores)
open PhysicalShiftedWindow MainMassFlight TerminalWalkScore

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt
local notation "date" => QG.Canonical.BH.IdleLaw.date

/-- The original bare weights on any retained list have total mass at
most one. This uses the collected bare input and the original key slices. -/
theorem retained_bareWeight_sum_le_one {i : Bool} {R : ℝ} {r₀ : Radius}
    {p : Body.Calibration r₀} {Y : Body.Assignment f p} {T : Table B}
    {D : Placement Y T} {L : Chart D} {N : Link D L}
    {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
    (Z : Sorted N Occ i h) (K : Finset (Live B)) :
    (∑ a ∈ K, Z.bareWeight a) ≤ 1 := by
  let U := lateInput f (QG.Canonical.BH.IdleLaw.actualAt Occ i h Z.col (ket 0))
  have hket : ‖ket (0 : Fin 3)‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  have hnorm : ‖U‖ = 1 := by
    have he : U = (f.occupied.symm.trans f.stopped).symm
        (QG.Canonical.BH.IdleLaw.actualAt Occ i h Z.col (ket 0)) :=
      (f.occupied.symm.trans f.stopped).eq_symm_apply.mpr (stopped_occupied_inverse _)
    rw [he, LinearIsometryEquiv.norm_map]
    change ‖((Occ.cols i R h).atTime Z.col) (ket 0)‖ = 1
    rw [((Occ.cols i R h).atTime Z.col).norm_map, hket]
  calc
    _ ≤ ∑ a ∈ K, ‖QG.Canonical.BH.IdleLaw.opened N Occ i h a Z.col (ket 0)‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => Z.bareWeight_le a
    _ ≤ ∑ a ∈ K, ‖visitPositiveSlice L a U‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _)
        (visit_opened_norm_le (N := N) (Occ := Occ) (i := i) (h := h) a Z.col (ket 0)) 2
    _ ≤ ‖U‖ ^ 2 := visitPositiveSlice_sum_le L K U
    _ = 1 := by rw [hnorm, one_pow]

/-- One fixed fitted stage and positive visit duration give a uniform
Gaussian error on the retained keys. The launch rejection and orbit
residual are paid once on the original bare mixture at collection. -/
theorem exists_sorted_retainedPageVisit_gaussian (i : Bool) (S : CompactDesign)
    (hmax : pageDate B.pair F i - sourceEnd B.pair i < S.maxTime) :
    ∃ floor > (0 : ℝ), ∃ radius > (0 : ℝ), ∃ gap > (0 : ℝ), ∃ b m cap : ℝ,
      0 < b ∧ b < m ∧ m < QG.Canonical.BH.atExhaustion B.pair F i ∧ alpha F < cap ∧
      ∀ η > (0 : ℝ), ∃ Rmin > (0 : ℝ),
      ∀ {R : ℝ} {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
        {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
        {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
        (Z : Sorted N Occ i h), Rmin ≤ R →
        let K := visitRetainedKeys Z S radius b m cap
        (∀ a ∈ K, 0 < Z.bareWeight a → StationaryDomain (T.atKey a).d) →
        ∀ {launchLoss orbitError cutsError peakLoss : ℝ},
          0 ≤ orbitError → startTime B R ≤ Z.col →
          translatedOrbit D Occ i h Z.col orbitError 0 (ket 0) →
          visitLaunchWeight L Occ i h (Z.settings \ K) ≤ launchLoss →
          QG.Canonical.BH.Page.allCuts B.pair F i Z.Y R cutsError →
          pageDate B.pair F i ≤ Z.Y.last → 2 * cutsError + peakLoss / R ^ 2 < gap →
          ∀ {ρ : State Letters} {τ : State Z.tape.H}, Reduced Z.Y.record.pull ρ τ →
            ∀ y, Page.peak Z.Y.d τ Z.Y.last y peakLoss →
              ∃ (center : Live B → ℝ) (variance : Live B → ℝ≥0),
                (∀ a ∈ K, 0 < Z.bareWeight a →
                  let P := T.atKey a
                  let u := origin B.Y i R
                  ∃ (domain : StationaryDomain P.d)
                    (V : FittedGaussianVisit S P R u y domain η),
                    center a = V.cut.center ∧ variance a = Real.toNNReal V.cut.variance ∧
                    CutFit S P R u y ∧ floor ≤ (stepAt P R u y : ℝ) * physicalStep a.val ∧
                    date P u P.noSlots + 2 * R ^ (5 / 2 : ℝ) ≤ Z.col) ∧
                |(scores Z).prob y - oldAverage Z (fun a j => if a ∈ K then
                  1 - cdf (gaussianReal 0 (variance a))
                    (Real.log (bareEigenvalue Z a j) / a.val.2.1 - center a) else 0)| ≤
                  η * (∑ a ∈ K, Z.bareWeight a) + (Real.sqrt launchLoss + orbitError) ^ 2 := by
  obtain ⟨floor, hf, radius, hr, gap, hg, b, m, cap, Mmin, hb, hbm, hm, hc, hpage⟩ :=
    exists_sorted_retainedPageVisit_coverage (B := B) i S hmax
  refine ⟨floor, hf, radius, hr, gap, hg, b, m, cap, hb, hbm, hm, hc, ?_⟩
  intro η hη
  obtain ⟨Mvisit, hvisit⟩ := exists_fittedVisit_gaussian_uniform (B := B) S hf hη
  let M := max 1 (max Mmin Mvisit)
  have hM₀ : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨10 * M, by positivity, ?_⟩
  intro R Occ h r₀ p Y T D L N Z hR K hdomain launchLoss orbitError cutsError peakLoss
    herr htime horbit hlaunch hcuts hlast hbudget ρ τ hred y hpeak
  have hM : max Mmin Mvisit ≤ R / 10 := (le_max_right 1 _).trans (by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
    linarith only [hR])
  obtain ⟨hK, hweight, hcoverage⟩ := hpage Z ((le_max_left _ _).trans hM)
  have hfit := hcoverage hcuts hlast hbudget hred y hpeak
  let u := origin B.Y i R
  let good (a : Live B) := a ∈ K ∧ 0 < Z.bareWeight a
  let fitted (a : Live B) (ha : good a) :
      FittedGaussianVisit S (T.atKey a) R u y (hdomain a ha.1 ha.2) η := by
    have hkey := ((mem_visitRetainedKeys Z S radius b m cap a).mp ha.1).2
    have hentry := hkey.2.2.2.1
    have hmass := (le_max_right Mmin Mvisit).trans (hM.trans (sorted_settingMass_lower Z (hK ha.1)))
    exact Classical.choice (hvisit (T.atKey a) R u y hmass hentry
      (hfit a ha.1 ha.2).1.1 (hfit a ha.1 ha.2).1.2 (hdomain a ha.1 ha.2))
  let center (a : Live B) := if ha : good a then (fitted a ha).cut.center else 0
  let variance (a : Live B) := if ha : good a then Real.toNNReal (fitted a ha).cut.variance else 0
  refine ⟨center, variance, ?_, ?_⟩
  · intro a ha hw
    have hgood : good a := ⟨ha, hw⟩
    exact ⟨hdomain a ha hw, fitted a hgood, dite_eq_left hgood, dite_eq_left hgood,
      (hfit a ha hw).1.1, (hfit a ha hw).1.2, (hfit a ha hw).2⟩
  have hGauss (a : Live B) (ha : a ∈ K) (hw : 0 < Z.bareWeight a) :
      let P := T.atKey a
      let n := stepAt P R u y
      GaussianComparison (observableLaw P.gates n P.initial
        (centeredScore P.gates n P.initial a.val.2.1 (center a))) (variance a) η := by
    have hw' : good a := ⟨ha, hw⟩
    simp only [center, variance, dite_eq_left hw']
    exact (fitted a hw').comparison
  have hpositive (a : Live B) (ha : a ∈ K) (hw : 0 < Z.bareWeight a) : 0 < a.val.2.1 :=
    (fitted a ⟨ha, hw⟩).mass_pos
  have hscore := scores_prob_retainedGaussian_error Z y K hK center variance (fun _ => η) hpositive hGauss
  have hw := hweight herr htime horbit hlaunch
  have hsum : (∑ a ∈ K, Z.bareWeight a * η) = η * (∑ a ∈ K, Z.bareWeight a) := by
    rw [← Finset.sum_mul, mul_comm η]
  rw [hsum] at hscore
  exact hscore.trans (add_le_add_right hw _)

end QG.Scalar.Microscopic.PhysicalCutCenter
