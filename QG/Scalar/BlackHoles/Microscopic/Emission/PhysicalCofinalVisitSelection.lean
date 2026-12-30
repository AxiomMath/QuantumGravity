import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCofinalVisitTape

/-! The original joint selector pays all three per-stage visit thresholds. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.RecordTape QG.Witness
open QG.Canonical.BH (atExhaustion origin sourceEnd)
open QG.Canonical.BH.IdleLaw (Opening Table Live)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassReference MainMassFlight PhysicalShiftedWindow PhysicalStationaryOpening
open PhysicalCompactRate QG.Scalar.Barriers QG.Scalar.Records
open QG.Scalar.Evaporation AutonomousMomentTransport
open private meshReciprocal meshReciprocal_tendsto from QG.Scalar.BlackHoles.Records.Histories.Mesh

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

/-- The Gaussian tolerance is chosen at each fixed stage, before its
mass threshold is paid. -/
def visitStageGaussianError (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

theorem visitStageGaussianError_tendsto :
    Tendsto visitStageGaussianError atTop (𝓝 0) := meshReciprocal_tendsto

/-- Common Page, mass and measured-arrival margins fixed before the
rounded stationary dyad selection. -/
structure CofinalVisitParameters (B : QG.Canonical.BH.System v f J F) (i : Bool) where
  duration : ℝ
  radius : ℝ
  gap : ℝ
  b : ℝ
  m : ℝ
  cap : ℝ
  totalTolerance : ℝ
  arrivalTolerance : ℝ
  periodTolerance : ℝ
  duration_pos : 0 < duration
  radius_pos : 0 < radius
  gap_pos : 0 < gap
  b_pos : 0 < b
  b_lt_m : b < m
  entry_lt : m < atExhaustion B.pair F i
  cap_gt : alpha F < cap
  totalTolerance_pos : 0 < totalTolerance
  arrivalTolerance_pos : 0 < arrivalTolerance
  periodTolerance_pos : 0 < periodTolerance
  totalTolerance_le : totalTolerance ≤ 1
  clock_margin : 7 * totalTolerance + 8 * periodTolerance ≤ radius
  upper_entry : atExhaustion B.pair F i + arrivalTolerance ≤ 2 * (1 - totalTolerance)
  lower_entry : m * (1 + totalTolerance) ≤ atExhaustion B.pair F i - arrivalTolerance
  calendar : ∀ᶠ R : ℝ in atTop, |origin B.Y i R / R ^ 3| + arrivalTolerance ≤ radius
  localize : ∀ {P : Tape} (d : Marginals P) (ρ : State P.H) {last R ε loss y : ℝ},
    pageDate B.pair F i ≤ last → 0 < R → 2 * ε + loss / R ^ 2 < gap →
    (∀ t ∈ Icc (0 : ℝ) last, ∃ s, d.size ρ (P.through t) s ∧
      |s / R ^ 2 - QG.Canonical.BH.Page.curve B.pair F i t| ≤ ε) →
    Page.peak d ρ last y loss → |y - pageDate B.pair F i| < radius

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (a : Live B) (L : LivePartnerLayout B.clock.s a.val),
    RoundedContact B a L k (D k) → Prop}

/-- The measured-design and fitted-score suppliers for the meshes of
one original rounded tail. All later keys use their selected design. -/
structure CofinalVisitReady {i : Bool} (C : CofinalVisitParameters B i)
    (A : RoundedTail D accept) (maxTime : ℝ) (hmax : 0 < maxTime) where
  dyadFloor : ℕ
  tail_floor : A.floor ≤ dyadFloor
  measuredDesign : ∀ (a : Live B) (ha : dyadFloor ≤ a.val.1) (T : Table B) {R : ℝ}, 0 < R →
    |a.val.2.1 / R - 1| ≤ C.totalTolerance →
    |mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i| ≤ C.arrivalTolerance →
    (T.atKey a).d = (A.inputs a (tail_floor.trans ha)).d →
    let P := T.atKey a
    let S := fixedStageCompactDesign (A.stage a.val.1) maxTime hmax
    P.d.ε ≤ C.periodTolerance ∧ VisitDesignFit S P ∧ P.d.x₀ + 2 * S.margin ≤ C.b ∧
      ∀ z ∈ Icc C.b C.m, z ^ 2 * mainMassRate P.d F z ≤ C.cap
  fittedVisit : ∀ (a : Live B), dyadFloor ≤ a.val.1 → ∀ (T : Table B) {R y : ℝ}, 0 < R →
    |y - pageDate B.pair F i| ≤ C.radius →
    let S := fixedStageCompactDesign (A.stage a.val.1) maxTime hmax
    VisitRetained T i R S C.radius C.b C.m C.cap a →
    ∀ domain : StationaryDomain (T.atKey a).d,
      CutFit S (T.atKey a) R (origin B.Y i R) y ∧
        C.duration ≤ (stepAt (T.atKey a) R (origin B.Y i R) y : ℝ) * physicalStep a.val ∧
        Nonempty (FittedGaussianVisit S (T.atKey a) R (origin B.Y i R) y domain
          (visitStageGaussianError (A.stage a.val.1)))

/-- Choose common Page margins first, then pay the exact stage rate,
visit-grid and Gaussian thresholds in the joint dyad selector. The
local and joint contact certificates are preserved on the same tail. -/
theorem exists_roundedTail_cofinalVisitReady (i : Bool) {maxTime : ℝ} (hmax₀ : 0 < maxTime)
    (hmax : pageDate B.pair F i - sourceEnd B.pair i < maxTime) (hmesh : mesh B.clock.s)
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      Nonempty (CofinalVisitReady C A maxTime hmax₀) := by
  obtain ⟨floor, hf, radius, hr, b, m, cap, hb, hbm, hm, hc, hpage⟩ :=
    exists_fixedStage_pageVisit_window (v := v) (f := f) B.pair F i hmax₀ hmax
  obtain ⟨η, hη, ε, hε, τ, hτ, hη₁, hclock, hupper, hlower, hcalendar⟩ :=
    exists_fixedStage_arrival_margins (B := B) i (hb.trans hbm) hm hr
  obtain ⟨gap, hg, hlocalize⟩ := peak_localized B.pair F i (alpha_pos F) (sigmaRate_pos F) hr
  let C : CofinalVisitParameters B i :=
    ⟨floor, radius, gap, b, m, cap, η, ε, τ, hf, hr, hg, hb, hbm, hm, hc,
      hη, hε, hτ, hη₁, hclock, hupper, hlower, hcalendar, hlocalize⟩
  choose Mpage hpage' using hpage
  choose Mscore hscore using fun k : ℕ =>
    exists_fittedVisit_gaussian_uniform (B := B) (fixedStageCompactDesign k maxTime hmax₀) hf
      (show 0 < visitStageGaussianError k by unfold visitStageGaussianError; positivity)
  have hStage : ∀ᶠ k : ℕ in atTop,
      (∃ Mmin : ℝ, ∀ {S : Schedule} {s : IdleLaw.Setting},
        ∀ (L : LivePartnerLayout S s) (d : StageDesign), Mmin ≤ s.2.1 →
          ∀ z ∈ Icc b m, z ^ 2 * mainMassRate (d.mesh L k) F z ≤ cap) ∧
      meshReciprocal k ≤ b ∧ meshReciprocal k / 4 ≤ τ :=
    (eventually_fixedStage_mainMassRate_cap F hb (hb.trans hbm) hc).and
      ((meshReciprocal_tendsto.eventually_le_const hb).and
        ((meshReciprocal_tendsto.div_const (4 : ℝ)).eventually_le_const
          (by simpa only [zero_div] using hτ)))
  obtain ⟨K, hk₀⟩ := eventually_atTop.mp hStage
  choose MRate hrate using fun k (hk : K ≤ k) => (hk₀ k hk).1
  let threshold (k : ℕ) (hk : K ≤ k) := max (MRate k hk) (max (Mpage k) (Mscore k))
  let Ready (k j : ℕ) : Prop := ∀ hk : K ≤ k, threshold k hk ≤ 0.45 * r j
  have hReady (k : ℕ) : ∀ᶠ j : ℕ in atTop, Ready k j := by
    have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    by_cases hk : K ≤ k
    · filter_upwards [ht.eventually_ge_atTop (threshold k hk / 0.45)] with j hj hk'
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.45)).mp hj |>.trans_eq (mul_comm _ _)
    · exact Eventually.of_forall fun _ hk' => (hk hk').elim
  let jointReady (k j : ℕ) (E : RoundedDyad D accept k j) := joint k j E ∧ Ready k j
  have hsupply (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, jointReady k j E := by
    filter_upwards [supply k, hReady k] with j hj hp
    obtain ⟨E, hE⟩ := hj
    exact ⟨E, hE, hp⟩
  obtain ⟨A, hA⟩ := exists_roundedTail_joint D accept hmesh jointReady hsupply
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (tendsto_atTop.mp A.cofinal K)
  let jmin := max A.floor j₀
  have hf₀ : A.floor ≤ jmin := le_max_left _ _
  have hstage (a : Live B) (ha : jmin ≤ a.val.1) : K ≤ A.stage a.val.1 :=
    hj₀ a.val.1 ((le_max_right _ _).trans ha)
  have hpaid (a : Live B) (ha : jmin ≤ a.val.1) :
      threshold (A.stage a.val.1) (hstage a ha) ≤ a.val.2.1 :=
    ((hA a.val.1 (hf₀.trans ha)).2 (hstage a ha)).trans a.property.2.1.1
  refine ⟨C, A, fun j hj => (hA j hj).1, ⟨⟨jmin,hf₀,?_,?_⟩⟩⟩
  · intro a ha T R hR htotal hentry hmesh
    let k := A.stage a.val.1
    let L := A.layout a (hf₀.trans ha)
    have hk : K ≤ k := hstage a ha
    have hmesh' : (T.atKey a).d = (D k).mesh L k :=
      hmesh.trans (A.inputs_mesh a (hf₀.trans ha))
    have hnorm := measured_visit_entry_lower T a i hR (hb.trans hbm).le htotal hentry hlower
    obtain ⟨hδ, hx⟩ := fixedStage_mesh_visit_margins hmax₀ L (D k)
    have hfit := fixedStage_visitDesignFit hmax₀ (T.atKey a) L (D k) hmesh'
      ((hk₀ k hk).2.1.trans (hbm.le.trans hnorm))
    refine ⟨?_, hfit, ?_, ?_⟩
    · rw [hmesh', hδ]
      exact (hk₀ k hk).2.2
    · rw [hmesh', hx]
      exact (hk₀ k hk).2.1
    · rw [hmesh']
      exact hrate k hk L (D k) ((le_max_left _ _).trans (hpaid a ha))
  · intro a ha T R y hR hy S hret domain
    let k := A.stage a.val.1
    have hp := (le_max_right (MRate k (hstage a ha)) _).trans (hpaid a ha)
    obtain ⟨hopen, hscale, hdesign, hentry, hcut, hmass, hcap⟩ := hret
    have hw := hpage' k (T.atKey a) hR ((le_max_left _ _).trans hp) hy hopen hscale
      hdesign hentry hcut hmass hcap
    exact ⟨hw.1, hw.2, hscore k (T.atKey a) R (origin B.Y i R) y ((le_max_right _ _).trans hp)
      hentry hw.1 hw.2 domain⟩

end QG.Scalar.Microscopic.PhysicalCutCenter
