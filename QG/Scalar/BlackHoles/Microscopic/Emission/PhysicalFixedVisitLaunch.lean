import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalFixedVisitDesign

/-! The fixed-stage design supplies the measured launch filter. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH (atExhaustion origin startTime)
open QG.Canonical.BH.IdleLaw (Live Chart Link Placement Sorted Table arrive)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassReference PhysicalShiftedWindow PhysicalStationaryOpening PhysicalCompactRate
open private meshReciprocal_tendsto from QG.Scalar.BlackHoles.Records.Histories.Mesh

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart D} {N : Link D L}

/-- With fixed flight and clock budgets, every sufficiently large
fixed stage supplies the finite design branch of the launch filter.
The radius threshold is paid for that stage's actual rate and bins. -/
theorem eventually_fixedStage_visitLaunch_design {b m cap τ maxTime : ℝ}
    (hmax : 0 < maxTime) (hb : 0 < b) (hbm : b ≤ m) (hc : alpha F < cap) (hτ : 0 < τ) :
    ∀ᶠ k : ℕ in atTop, ∃ Mmin : ℝ,
      ∀ {R : ℝ} {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
        {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
        {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
        (Z : Sorted N Occ i h), Mmin ≤ R / 10 →
        ∀ {η ε : ℝ}, m * (1 + η) ≤ atExhaustion B.pair F i - ε →
        ∀ a ∈ Z.settings, |a.val.2.1 / R - 1| ≤ η →
          |mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i| ≤ ε →
          ∀ (layout : LivePartnerLayout B.clock.s a.val) (d : StageDesign),
            (T.atKey a).d = d.mesh layout k →
            let P := T.atKey a
            P.d.ε ≤ τ ∧ VisitDesignFit (fixedStageCompactDesign k maxTime hmax) P ∧
              P.d.x₀ + 2 * (fixedStageCompactDesign k maxTime hmax).margin ≤ b ∧
              ∀ z ∈ Icc b m, z ^ 2 * mainMassRate P.d F z ≤ cap := by
  have hm := hb.trans_le hbm
  have hperiod := (meshReciprocal_tendsto.div_const (4 : ℝ)).eventually_le_const
    (show (0 : ℝ) / 4 < τ by simpa only [zero_div] using hτ)
  filter_upwards [eventually_fixedStage_mainMassRate_cap F hb hm hc,
    meshReciprocal_tendsto.eventually_le_const hb, hperiod] with k hk hcut hclock
  obtain ⟨Mmin, hcap⟩ := hk
  refine ⟨Mmin, ?_⟩
  intro R Occ h r₀ p Y T D L N Z hM η ε hlower a ha htotal hentry layout d hmesh
  have hR : 0 < R := (zero_lt_one.trans Occ.floor).trans_le h
  have hnorm := measured_visit_entry_lower T a i hR hm.le htotal hentry hlower
  obtain ⟨hε, hx⟩ := fixedStage_mesh_visit_margins hmax layout d
  have hfit := fixedStage_visitDesignFit hmax (T.atKey a) layout d hmesh (hcut.trans (hbm.trans hnorm))
  refine ⟨?_, hfit, ?_, ?_⟩
  · rw [hmesh, hε]
    exact hclock
  · rw [hmesh, hx]
    exact hcut
  · rw [hmesh]
    exact hcap layout d (hM.trans (sorted_settingMass_lower Z ha))

/-- On measured matching keys backed by the original fixed rounded
stage, the finite design tests cost no further launch weight. -/
theorem eventually_fixedStage_visitLaunch_excluded {b m cap radius τ maxTime : ℝ}
    (hmax : 0 < maxTime) (hb : 0 < b) (hbm : b ≤ m) (hc : alpha F < cap) (hτ : 0 < τ) :
    ∀ᶠ k : ℕ in atTop, ∃ Mmin : ℝ,
      ∀ {R : ℝ} {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
        {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
        {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
        (Z : Sorted N Occ i h), Mmin ≤ R / 10 →
        ∀ {η ε sourceLoss arrivalLoss : ℝ},
          arrive (T := T) Occ i h arrivalLoss ε →
          1 - sourceLoss ≤ (B.Y.μ (startTime B R) (visitBareLaunch Occ i h)).real
            (PhysicalArrival.sourceLabels B i R η) →
          η ≤ 1 →
          |origin B.Y i R / R ^ 3| + ε ≤ radius →
          7 * η + 8 * τ ≤ radius →
          atExhaustion B.pair F i + ε ≤ 2 * (1 - η) →
          m * (1 + η) ≤ atExhaustion B.pair F i - ε →
          (∀ a ∈ Z.settings, |a.val.2.1 / R - 1| ≤ η →
            |mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i| ≤ ε →
            ∃ (layout : LivePartnerLayout B.clock.s a.val) (d : StageDesign),
              (T.atKey a).d = d.mesh layout k) →
          visitLaunchWeight L Occ i h
            (Z.settings \ visitRetainedKeys Z (fixedStageCompactDesign k maxTime hmax) radius b m cap) ≤
            sourceLoss + arrivalLoss := by
  filter_upwards [eventually_fixedStage_visitLaunch_design (B := B) (i := i) hmax hb hbm hc hτ]
    with k hk
  obtain ⟨Mmin, hdesign⟩ := hk
  refine ⟨Mmin, ?_⟩
  intro R Occ h r₀ p Y T D L N Z hM η ε sourceLoss arrivalLoss harrive hsource hη horigin
    hscale hupper hlower hfixed
  refine visitLaunchWeight_excluded_le_of_arrive Z _ radius b m cap harrive hsource hη
    (hb.le.trans hbm) horigin hscale hupper hlower ?_
  intro a ha htotal hentry
  obtain ⟨layout, d, hmesh⟩ := hfixed a ha htotal hentry
  exact hdesign Z hM hlower a ha htotal hentry layout d hmesh

end QG.Scalar.Microscopic.PhysicalCutCenter
