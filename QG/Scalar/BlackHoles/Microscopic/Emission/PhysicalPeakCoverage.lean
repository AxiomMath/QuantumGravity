import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitDates

/-! Uniform compact-fit coverage for the registered near-peak score visits. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.RecordTape QG.Recognition QG.Witness
open QG.Canonical.BH.IdleLaw (Opening Live Table Placement Chart Link Sorted)

open QG.Canonical.BH.Page (pageDate)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassReference MainMassFlight PhysicalShiftedWindow
open QG.Scalar.Evaporation

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

private theorem exists_visit_rateBand (S : CompactDesign) (F : Barrier) :
    ∃ Mmin : ℝ, ∀ {s : IdleLaw.Setting} {B : QG.Canonical.BH.System v f J F}
      (P : Opening B s), Mmin ≤ s.2.1 → VisitDesignFit S P →
      IdleLaw.mass s P.initial ≤ 2 * s.2.1 →
      Nonempty (RateBand (mainMassRate P.d F) (P.d.x₀ + S.margin)
        (IdleLaw.mass s P.initial / s.2.1)) := by
  obtain ⟨_, _, _, _, _, hband⟩ := uniformRateBand F S.modes S.rateLower
    S.frequencyLower S.frequencyUpper S.modeCount S.bandwidth S.xLower 2
    S.rateLower_pos S.frequencyLower_pos (S.frequencyLower_pos.trans_le S.frequency_order)
    S.modeCount_nonneg S.bandwidth_pos S.xLower_pos S.xLower_le
  obtain ⟨Mlog, hlog⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * (2 * Real.pi) / S.bandwidth)))
  refine ⟨max 1 Mlog, fun {s B} P hM hfit hentry => ?_⟩
  have hpos := zero_lt_one.trans_le ((le_max_left _ _).trans hM)
  have hlog' := hlog _ ((le_max_right _ _).trans hM)
  have hlog₁ := (le_max_left _ _).trans hlog'
  have hL₁ : 1 ≤ length₂ s := one_le_pow₀ hlog₁
  have hL := zero_lt_one.trans_le hL₁
  have hgrid : 2 * (2 * Real.pi / length₂ s) ≤ S.bandwidth := by
    have h := (div_le_iff₀ S.bandwidth_pos).mp ((le_max_right _ _).trans hlog')
    have hlogL : Real.log s.2.1 ≤ length₂ s := le_self_pow₀ hlog₁ (by decide)
    rw [← mul_div_assoc, div_le_iff₀ hL]
    exact h.trans (by rw [mul_comm S.bandwidth]; exact
      mul_le_mul_of_nonneg_right hlogL S.bandwidth_pos.le)
  have hlo : S.xLower ≤ P.d.x₀ + S.margin := hfit.x₀.trans (le_add_of_nonneg_right S.margin_pos.le)
  have hord : P.d.x₀ + S.margin ≤ IdleLaw.mass s P.initial / s.2.1 := by
    linarith only [hfit.entryMargin, S.margin_pos]
  obtain ⟨flight, _⟩ := hband P.d hpos hL₁ hfit.rateLower hfit.low hfit.high hfit.modeCount
    hfit.modes hfit.bandwidth hgrid hlo hord ((div_le_iff₀ hpos).mpr hentry)
  exact ⟨flight⟩

/-- One compact stage has a key-independent near-peak date interval.
The finite suppliers are the normalized opening calendar and clock scale,
the entry and cutoff bounds, and the mass-squared rate cap on the
specified compact segment. -/
theorem exists_pageVisit_window (a : QG.Canonical.BH.Pair J) (F : Barrier) (i : Bool)
    (S : CompactDesign) (hmax : pageDate a F i - QG.Canonical.BH.sourceEnd a i < S.maxTime) :
    ∃ T > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ b m A Mmin : ℝ,
      0 < b ∧ b < m ∧ m < QG.Canonical.BH.atExhaustion a F i ∧ alpha F < A ∧
      ∀ {s : IdleLaw.Setting} {B : QG.Canonical.BH.System v f J F}
        (P : Opening B s) {R u y : ℝ}, 0 < R → Mmin ≤ s.2.1 →
        |y - pageDate a F i| ≤ δ →
        |(u + opens s) / R ^ 3 - QG.Canonical.BH.sourceEnd a i| ≤ δ →
        |visitTimeScale P / R ^ 3 - 1| ≤ δ →
        VisitDesignFit S P → IdleLaw.mass s P.initial ≤ 2 * s.2.1 →
        P.d.x₀ + 2 * S.margin ≤ b → m ≤ IdleLaw.mass s P.initial / s.2.1 →
        (∀ z ∈ Icc b m, z ^ 2 * mainMassRate P.d F z ≤ A) →
        CutFit S P R u y ∧ T ≤ (stepAt P R u y : ℝ) * physicalStep s := by
  obtain ⟨he, hp, hbefore⟩ := pageElapsed_interior a F i
  have hα := QG.Scalar.Barriers.alpha_pos F
  obtain ⟨b, m, A, hb, hbm, hm, hA, hflight⟩ := exists_cubic_flight_margin he hα hbefore
  let upper := min S.maxTime ((m ^ 3 - b ^ 3) / (3 * A))
  obtain ⟨T, hT, δ, hδ, hwindow⟩ := exists_visitElapsed_window
    (F := F) (v := v) (f := f) (J := J) (sub_pos.mp hp) (lt_min hmax hflight)
  obtain ⟨Mstep, hstep⟩ := eventually_small_visit_blocks hT
  obtain ⟨Mband, hband⟩ := exists_visit_rateBand (v := v) (f := f) (J := J) S F
  refine ⟨T, hT, δ, hδ, b, m, A, max Mstep Mband, hb, hbm, hm, hA, ?_⟩
  intro s B P R u y hR hM hy hopen hscale hdesign hentry hcut hmass hcap
  obtain ⟨hM₀, hL, hs, hblock⟩ := hstep s ((le_max_left _ _).trans hM)
  obtain ⟨flight⟩ := hband P ((le_max_right _ _).trans hM) hdesign hentry
  have htime : (m ^ 3 - b ^ 3) / (3 * A) ≤ travelTime (mainMassRate P.d F)
      (IdleLaw.mass s P.initial / s.2.1) (P.d.x₀ + 2 * S.margin) :=
    flight.travelTime_cubic_lower (by linarith only [S.margin_pos]) hcut hbm.le hmass
      (hα.trans hA) hcap
  have hw : 2 * T ≤ visitElapsed P R u y ∧ visitElapsed P R u y ≤ upper :=
    hwindow P hR hy hopen hscale
  exact cutFit_of_visitElapsed P R u y hT hM₀ hL hs hblock hdesign hw.1
    (hw.2.trans (min_le_min le_rfl htime))

section Sorted

variable {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}
  (Z : Sorted N A i h)

/-- The active dyad bounds make a fixed mass threshold uniform over
all settings of the sorted tape. -/
theorem sorted_settingMass_lower {key : Live B} (hk : key ∈ Z.settings) :
    R / 10 ≤ key.val.2.1 := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hactive := Z.active key hk
  have hm := hactive.1.2.1.1
  have hr := hactive.2.1.1
  linarith only [hm, hr, hR]

end Sorted

open private terminal_sizes_on_reduction from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTests

/-- At a fixed compact stage, one mass threshold, date radius and
entropy gap work on every sorted tape of the given pulse. The receiver's
terminal allowance still uses the actual collection date. -/
theorem exists_sorted_pageVisit_coverage (i : Bool) (S : CompactDesign)
    (hmax : pageDate B.pair F i - QG.Canonical.BH.sourceEnd B.pair i < S.maxTime) :
    ∃ floor > (0 : ℝ), ∃ radius > (0 : ℝ), ∃ gap > (0 : ℝ), ∃ b m cap Mmin : ℝ,
      0 < b ∧ b < m ∧ m < QG.Canonical.BH.atExhaustion B.pair F i ∧ alpha F < cap ∧
      ∀ {R : ℝ} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
        {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
        {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
        (Z : Sorted N A i h) (K : Finset (Live B)), K ⊆ Z.settings → Mmin ≤ R / 10 →
        (∀ key ∈ K, 0 < Z.bareWeight key →
          let P := T.atKey key
          let M := key.val.2.1
          let u := QG.Canonical.BH.origin B.Y i R
          |(u + opens key.val) / R ^ 3 - QG.Canonical.BH.sourceEnd B.pair i| ≤ radius ∧
          |visitTimeScale P / R ^ 3 - 1| ≤ radius ∧ VisitDesignFit S P ∧
          IdleLaw.mass key.val P.initial ≤ 2 * M ∧ P.d.x₀ + 2 * S.margin ≤ b ∧
          m ≤ IdleLaw.mass key.val P.initial / M ∧
          ∀ z ∈ Icc b m, z ^ 2 * mainMassRate P.d F z ≤ cap) →
        ∀ {ε loss : ℝ}, QG.Canonical.BH.Page.allCuts B.pair F i Z.Y R ε →
          pageDate B.pair F i ≤ Z.Y.last → 2 * ε + loss / R ^ 2 < gap →
          ∀ {ρ : State Letters} {τ : State Z.tape.H}, Reduced Z.Y.record.pull ρ τ →
            ∀ y, Page.peak Z.Y.d τ Z.Y.last y loss →
              ∀ key ∈ K, 0 < Z.bareWeight key →
                let u := QG.Canonical.BH.origin B.Y i R
                let P := T.atKey key
                (CutFit S P R u y ∧ floor ≤ (stepAt P R u y : ℝ) * physicalStep key.val) ∧
                QG.Canonical.BH.IdleLaw.date P u P.noSlots + 2 * R ^ (5 / 2 : ℝ) ≤ Z.col := by
  obtain ⟨floor, hf, radius, hr, b, m, cap, Mmin, hb, hbm, hm, hc, hwindow⟩ :=
    exists_pageVisit_window (v := v) (f := f) B.pair F i S hmax
  obtain ⟨gap, hg, hloc⟩ := QG.Scalar.Records.peak_localized B.pair F i
    (QG.Scalar.Barriers.alpha_pos F) (QG.Scalar.Barriers.sigmaRate_pos F) hr
  refine ⟨floor, hf, radius, hr, gap, hg, b, m, cap, Mmin, hb, hbm, hm, hc, ?_⟩
  intro R Occ h r₀ p Y T D L N Z K hK hM hgood ε loss hcuts hlast hbudget ρ τ hred y hy key hk hw
  have hR : 0 < R := (zero_lt_one.trans Occ.floor).trans_le h
  have hnear := hloc Z.Y.d τ hlast hR hbudget (terminal_sizes_on_reduction hcuts hred) hy
  obtain ⟨hdate, hscale, hdesign, hentry, hcut, hmass, hcap⟩ := hgood key hk hw
  exact ⟨hwindow (T.atKey key) hR (hM.trans (sorted_settingMass_lower Z (hK hk)))
    hnear.le hdate hscale hdesign hentry hcut hmass hcap, (Z.active key (hK hk)).2.2⟩

end QG.Scalar.Microscopic.PhysicalCutCenter
