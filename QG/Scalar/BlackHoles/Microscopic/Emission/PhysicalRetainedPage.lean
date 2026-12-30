import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedArrival
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedCovariance

/-! Compact Page coverage and bare-weight control on the same filtered settings. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.ScalarModel.RecordTape QG.Recognition
open QG.Canonical.BH (origin sourceEnd startTime)
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table translatedOrbit)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassFlight PhysicalShiftedWindow

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart D} {N : Link D L}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt
local notation "date" => QG.Canonical.BH.IdleLaw.date

/-- Whole-age covariance removes the leakage budget. The remaining
error is the single graph residual of the actual collected orbit. -/
theorem visitRetained_bareWeight_le_of_collection (Z : Sorted N Occ i h) (S : CompactDesign)
    (radius b m cap : ℝ) {loss err : ℝ} (he : 0 ≤ err)
    (ht : startTime B R ≤ Z.col)
    (hOrbit : translatedOrbit D Occ i h Z.col err 0 (ket 0))
    (hlaunch : visitLaunchWeight L Occ i h (Z.settings \ visitRetainedKeys Z S radius b m cap) ≤ loss) :
    (∑ a ∈ Z.settings \ visitRetainedKeys Z S radius b m cap, Z.bareWeight a) ≤
      (Real.sqrt loss + err) ^ 2 := by
  have hK := visitTranslatedWeight_eq_launch Z
    (Z.settings \ visitRetainedKeys Z S radius b m cap) Finset.sdiff_subset ht
  have htransfer : let K := Z.settings \ visitRetainedKeys Z S radius b m cap
      visitTranslatedWeight Z K ≤ visitLaunchWeight L Occ i h K + 0 := by
    simp only [add_zero, hK, le_refl]
  simpa only [add_zero] using visitRetained_bareWeight_le Z S radius b m cap he hOrbit hlaunch htransfer

/-- One compact stage fixes all tolerances before the tape and before
the launch and orbit errors. The retained tape carries the Page visit
and the original collection allowance, with the omitted bare weight
controlled by the same rejected-key launch event. -/
theorem exists_sorted_retainedPageVisit_coverage (i : Bool) (S : CompactDesign)
    (hmax : pageDate B.pair F i - sourceEnd B.pair i < S.maxTime) :
    ∃ floor > (0 : ℝ), ∃ radius > (0 : ℝ), ∃ gap > (0 : ℝ), ∃ b m cap Mmin : ℝ,
      0 < b ∧ b < m ∧ m < QG.Canonical.BH.atExhaustion B.pair F i ∧ alpha F < cap ∧
      ∀ {R : ℝ} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
        {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
        {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
        (Z : Sorted N A i h), Mmin ≤ R / 10 →
        let K := visitRetainedKeys Z S radius b m cap
        K ⊆ Z.settings ∧
        (∀ {loss err : ℝ}, 0 ≤ err → startTime B R ≤ Z.col →
          translatedOrbit D A i h Z.col err 0 (ket 0) →
          visitLaunchWeight L A i h (Z.settings \ K) ≤ loss →
          (∑ a ∈ Z.settings \ K, Z.bareWeight a) ≤ (Real.sqrt loss + err) ^ 2) ∧
        (∀ {ε loss : ℝ}, QG.Canonical.BH.Page.allCuts B.pair F i Z.Y R ε →
          pageDate B.pair F i ≤ Z.Y.last → 2 * ε + loss / R ^ 2 < gap →
          ∀ {ρ : State Letters} {τ : State Z.tape.H}, Reduced Z.Y.record.pull ρ τ →
            ∀ y, Page.peak Z.Y.d τ Z.Y.last y loss →
              ∀ a ∈ K, 0 < Z.bareWeight a →
                let u := origin B.Y i R
                let P := T.atKey a
                (CutFit S P R u y ∧ floor ≤ (stepAt P R u y : ℝ) * physicalStep a.val) ∧
                date P u P.noSlots + 2 * R ^ (5 / 2 : ℝ) ≤ Z.col) := by
  obtain ⟨floor, hf, radius, hr, gap, hg, b, m, cap, Mmin, hb, hbm, hm, hc, hvisit⟩ :=
    exists_sorted_pageVisit_coverage i S hmax
  refine ⟨floor, hf, radius, hr, gap, hg, b, m, cap, Mmin, hb, hbm, hm, hc, ?_⟩
  intro R A h r₀ p Y T D L N Z hM K
  have hK : K ⊆ Z.settings := Finset.filter_subset _ _
  refine ⟨hK, fun he ht hO hL => visitRetained_bareWeight_le_of_collection Z S radius b m cap he ht hO hL, ?_⟩
  apply hvisit Z K hK hM
  intro a ha _
  exact ((mem_visitRetainedKeys Z S radius b m cap a).mp ha).2

end QG.Scalar.Microscopic.PhysicalCutCenter
