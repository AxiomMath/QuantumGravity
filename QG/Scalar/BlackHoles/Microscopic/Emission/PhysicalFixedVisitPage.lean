import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalFixedVisitLaunch

/-! The Page flight margins are fixed before choosing the stationary stage. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH (atExhaustion origin sourceEnd)
open QG.Canonical.BH.IdleLaw (Opening)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassReference MainMassFlight PhysicalShiftedWindow
open QG.Scalar.Barriers
open private exists_visit_rateBand from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalPeakCoverage

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

/-- For the explicit compact designs, the Page flight and clock
tolerances can be chosen before the angular and cutoff stage. Only the
finite-grid mass threshold depends on that stage. -/
theorem exists_fixedStage_pageVisit_window (a : QG.Canonical.BH.Pair J) (F : Barrier)
    (i : Bool) {maxTime : ℝ} (hmax₀ : 0 < maxTime)
    (hmax : pageDate a F i - sourceEnd a i < maxTime) :
    ∃ floor > (0 : ℝ), ∃ radius > (0 : ℝ), ∃ b m cap : ℝ,
      0 < b ∧ b < m ∧ m < atExhaustion a F i ∧ alpha F < cap ∧
      ∀ k : ℕ, ∃ Mmin : ℝ,
        ∀ {s : IdleLaw.Setting} {B : QG.Canonical.BH.System v f J F}
          (P : Opening B s) {R u y : ℝ}, 0 < R → Mmin ≤ s.2.1 →
          |y - pageDate a F i| ≤ radius →
          |(u + opens s) / R ^ 3 - sourceEnd a i| ≤ radius →
          |visitTimeScale P / R ^ 3 - 1| ≤ radius →
          VisitDesignFit (fixedStageCompactDesign k maxTime hmax₀) P →
          IdleLaw.mass s P.initial ≤ 2 * s.2.1 →
          P.d.x₀ + 2 * (fixedStageCompactDesign k maxTime hmax₀).margin ≤ b →
          m ≤ IdleLaw.mass s P.initial / s.2.1 →
          (∀ z ∈ Icc b m, z ^ 2 * mainMassRate P.d F z ≤ cap) →
          CutFit (fixedStageCompactDesign k maxTime hmax₀) P R u y ∧
            floor ≤ (stepAt P R u y : ℝ) * physicalStep s := by
  obtain ⟨he, hp, hbefore⟩ := pageElapsed_interior a F i
  have hα := alpha_pos F
  obtain ⟨b, m, cap, hb, hbm, hm, hc, hflight⟩ := exists_cubic_flight_margin he hα hbefore
  let upper := min maxTime ((m ^ 3 - b ^ 3) / (3 * cap))
  obtain ⟨floor, hf, radius, hr, hwindow⟩ :=
    exists_visitElapsed_window (F := F) (v := v) (f := f) (J := J)
      (sub_pos.mp hp) (lt_min hmax hflight)
  obtain ⟨Mstep, hstep⟩ := eventually_small_visit_blocks hf
  refine ⟨floor, hf, radius, hr, b, m, cap, hb, hbm, hm, hc, ?_⟩
  intro k
  let S := fixedStageCompactDesign k maxTime hmax₀
  obtain ⟨Mband, hband⟩ := exists_visit_rateBand (v := v) (f := f) (J := J) S F
  refine ⟨max Mstep Mband, ?_⟩
  intro s B P R u y hR hM hy hopen hclock hdesign hentry hcut hmass hcap
  obtain ⟨hM₀, hL, hs, hblock⟩ := hstep s ((le_max_left _ _).trans hM)
  obtain ⟨flight⟩ := hband P ((le_max_right _ _).trans hM) hdesign hentry
  have ht : (m ^ 3 - b ^ 3) / (3 * cap) ≤ travelTime (mainMassRate P.d F)
      (IdleLaw.mass s P.initial / s.2.1) (P.d.x₀ + 2 * S.margin) :=
    flight.travelTime_cubic_lower
      (by linarith only [S.margin_pos]) hcut hbm.le hmass (hα.trans hc) hcap
  have hw : 2 * floor ≤ visitElapsed P R u y ∧ visitElapsed P R u y ≤ upper :=
    hwindow P hR hy hopen hclock
  exact cutFit_of_visitElapsed P R u y hf hM₀ hL hs hblock hdesign hw.1
    (hw.2.trans (min_le_min le_rfl ht))

/-- The fixed Page radius leaves positive clock and measured entry
budgets before selecting the stage or taking a radius threshold. -/
theorem exists_fixedStage_arrival_margins (i : Bool) {m radius : ℝ}
    (hm : 0 < m) (hentry : m < atExhaustion B.pair F i) (hr : 0 < radius) :
    ∃ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ τ > (0 : ℝ),
      η ≤ 1 ∧ 7 * η + 8 * τ ≤ radius ∧
      atExhaustion B.pair F i + ε ≤ 2 * (1 - η) ∧
      m * (1 + η) ≤ atExhaustion B.pair F i - ε ∧
      ∀ᶠ R : ℝ in atTop, |origin B.Y i R / R ^ 3| + ε ≤ radius := by
  let E := atExhaustion B.pair F i
  have hgap : 0 < E - m := sub_pos.mpr hentry
  have hbefore := sourceEnd_before_extinction B.pair F i (by linarith only [alpha_mesh_lt F])
  have hePow : E ^ 3 < (1 : ℝ) ^ 3 := by
    change (QG.Canonical.BH.muLaw B.pair F i (sourceEnd B.pair i)) ^ 3 < _
    rw [mass_cube B.pair F i hbefore, one_pow]
    have hnonneg : 0 ≤ 3 * alpha F * sourceEnd B.pair i :=
      mul_nonneg (by linarith only [alpha_pos F]) (by linarith only [(sourceEnd_bounds B.pair i).1])
    linarith only [(mf_cube B.pair i).2, hnonneg]
  have he : E < 1 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) hePow
  let η := min (1 / 8 : ℝ) (min (radius / 28) ((E - m) / (4 * m)))
  let ε := min (1 / 4 : ℝ) (min (radius / 4) ((E - m) / 4))
  let τ := radius / 32
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (div_pos hgap (by positivity)))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (div_pos hgap (by norm_num)))
  have hη₁ : η ≤ 1 / 8 := min_le_left _ _
  have hηr : η ≤ radius / 28 := (min_le_right _ _).trans (min_le_left _ _)
  have hηm : η ≤ (E - m) / (4 * m) := (min_le_right _ _).trans (min_le_right _ _)
  have hε₁ : ε ≤ 1 / 4 := min_le_left _ _
  have hεr : ε ≤ radius / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεm : ε ≤ (E - m) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, ε, hε, τ, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hη₁]
  · dsimp [τ]
    linarith only [hηr, hr]
  · linarith only [he, hε₁, hη₁]
  · have h := (le_div_iff₀ (show 0 < 4 * m by positivity)).mp hηm
    linarith only [h, hεm, hgap]
  · filter_upwards [visit_origin_eventually B i (show 0 < radius / 4 by positivity)] with R hR
    linarith only [hR, hεr, hr]

end QG.Scalar.Microscopic.PhysicalCutCenter
