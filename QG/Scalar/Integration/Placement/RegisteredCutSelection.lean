import QG.Scalar.Integration.Placement.RegisteredCutFixed
import QG.Scalar.Integration.Emission.RegisteredVisitStages
import QG.Scalar.Integration.Emission.RegisteredDrawStages
import QG.Scalar.Integration.Operations.RegisteredCommonClock
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedParityTerminal
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalFixedStageEarlyDefaults

/-! Both Page visits, the ordinary and parity interiors and all
terminal contacts on a single refinement of the registered clock. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH (sourceEnd)
open Canonical.BH.IdleLaw (Live)
open Canonical.BH.Page (pageDate)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign SignedTail FullSignedTail FixedStageEarlyContacts)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalSelectedBodyWidth (width)
open QG.Scalar.Microscopic.PhysicalSelectedParitySource (Selection)
open QG.Scalar.Microscopic.PhysicalSelectedTerminalBodies (Selected)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)
open private eventually_setting_step from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

universe u

/-- Both Page visits and both interior graphs are obtained using
the very shell data chosen for the original mounted columns. -/
theorem exists_original_cut_selection (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (clock : RegisteredClockStarts a A extra) (H : Barrier)
    {τ p q maxTime : ℝ} (hτ : τ ∈ Ioc 0 (1/2048))
    (hp : 8 * Real.pi + 2 < p) (hq : 5 ≤ q) (δ Cmin : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hmax₀ : 0 < maxTime) (hmax : ∀ i, pageDate a H i - sourceEnd a i < maxTime)
    (request : ℕ → StageDesign → ℕ → Prop)
    (supply : ∀ k D, D.A = p → Cmin k ≤ D.C → ∀ᶠ j in atTop, request k D j) :
    ∃ (D : ℕ → StageDesign) (stage : ℕ → ℕ) (shell : ℕ → OriginalStage),
      (∀ k, (D k).A = p ∧ Cmin k ≤ (D k).C) ∧ Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
    ∀ᶠ N : ℕ in atTop, (∀ j ≥ N, let k := stage j
      request k (D k) j ∧ width k (D k) ((shell k).count + 3) ≤ r j ^ (1/10 : ℝ) ∧
      (shell k).Ready c QG.Scalar.Binding.radiusCalibration τ k (D k) j) ∧
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
      (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
      let x := ChartRestriction.cut (finalCut F plan o) hs hr
      ∀ {w : Field x} {f : Factors x} (sys : Canonical.BH.System w f J H),
        sys.pair = a → sys.clock.s = clock.schedule N → sigmaRate H ≤ 0.0036 →
      ∀ (hm : mesh sys.clock.s) (L : ∀ l : Live sys, QG.Scalar.Microscopic.LivePartnerLayout sys.clock.s l.val)
        {available : ℕ → StageDesign → ℕ → Prop} (tests : StageTests.{u} sys available)
        {ready : ℕ → ℕ → Prop},
        (∀ j ≥ N, available (stage j) (D (stage j)) j ∧ ready (stage j) j) →
      ∃ (W : ∀ k, StageFilling sys QG.Scalar.Binding.radiusCalibration τ k)
        (Z : Selection (A := p) (q := q) (δ := δ) (hmesh := hm) (ready := ready) W tests hmax₀)
        (P : FixedStageEarlyContacts Z.selected.signed 0 (D 0)),
        let S := Z.selected.signed
        (∀ k, OriginalStage.mk (W k).rate (W k).count (W k).exteriorRadius (W k).bound
          (Z.fixed k).hard = shell k) ∧ S.design = D ∧ S.tail.floor = N ∧
        S.tail.stage = stage ∧ (∀ j ≥ N, (W 0).Ready (D 0) j) ∧
        P.defaults.DatedExitReady ∧ ∀ l hl, S.tail.layout l hl = L l := by
  obtain ⟨D, hD, chooseStage⟩ := exists_draw_stages.{u} H δ Cmin hp hq hδ
  obtain ⟨shell, floor, price, interior⟩ :=
    exists_original_fixed_stages c QG.Scalar.Binding.radiusCalibration hτ.1 hτ.2 D
  choose paid hpaid page using fun i => exists_visit_stages a H i hmax₀ (hmax i)
  choose more hmore using fun k => eventually_atTop.mp (supply k (D k) (hD k).1 (hD k).2)
  let costs (k j : ℕ) := floor k ≤ j ∧ more k ≤ j ∧ ∀ i, paid i k j
  obtain ⟨stage, mono, cofinal, slow, late⟩ := chooseStage costs
    (fun k => (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      (eventually_all.mpr fun i => hpaid i k)))
  obtain ⟨j₀, hstep⟩ := eventually_atTop.mp
    (eventually_setting_step _ (clock.timing 0).2.2.2.2.2.2.1)
  refine ⟨D, stage, shell, hD, mono, cofinal, slow, ?_⟩
  filter_upwards [late, eventually_ge_atTop j₀, eventually_ge_atTop (floor 0)] with N hN h₀ hbase
  refine ⟨fun j hj => ⟨hmore _ _ (hN.1 j hj).1.2.1, price _ _ (hN.1 j hj).1.1⟩, ?_⟩
  intro axes m F plan o ρ hs hr x w f sys pair same hσ hm L available tests ready supplied
  have hf : sys.clock.s.floor = N := by rw [same, (clock.timing N).1]
  obtain ⟨W, U, V, fixed, body⟩ := interior F plan o hs hr sys
  obtain ⟨T, design, debit, first, date, exit, passed⟩ :=
    hN.2 sys hσ hm hf.ge (fun j hj => by rw [same]; exact hstep j (h₀.trans (hf.ge.trans hj)))
      L tests (fun j hj => (supplied _ (hf.ge.trans hj)).1)
  subst D stage
  have start := first.trans hf
  let S : SignedTail.{u} sys p q (fun _ => 1/16) δ hm ready :=
    { T.signed with selected := fun j hj =>
        ⟨(supplied j (start.ge.trans hj)).2, (T.signed.selected j hj).2⟩ }
  let full : FullSignedTail.{u} sys p q (fun _ => 1/16) δ hm ready := ⟨S, T.full, T.finished⟩
  have selected (j) (hj : S.tail.floor ≤ j) :=
    body (S.tail.stage j) j (hN.1 j (start.ge.trans hj)).1.1
  let Z : Selected (A := p) (q := q) (δ := δ) (hmesh := hm) (ready := ready) W tests hmax₀ :=
    ⟨full, debit, U, fun l hl => ⟨(selected _ hl).1, (selected _ hl).2.1⟩,
      fun _ hl => exit _ hl, (eventually_ge_atTop N).mono fun j hj => (hN.1 _ hj).2,
      fun l hl => (passed l hl).2,
      fun i => page i pair S.tail (fun j hj => (hN.1 j (start.ge.trans hj)).1.2.2 i)⟩
  let Z' : Selection (A := p) (q := q) (δ := δ) (hmesh := hm) (ready := ready) W tests hmax₀ :=
    ⟨Z, V, fun _ hl => (selected _ hl).2.2⟩
  have live (l : Live sys) : S.tail.floor ≤ l.val.1 := first.le.trans l.property.1.1
  let P : FixedStageEarlyContacts S 0 (S.design 0) :=
    ⟨fun l _ => L l, fun l he => False.elim (he.not_ge (live l)),
      fun l he => False.elim (he.not_ge (live l))⟩
  exact ⟨W, Z', P, fixed, rfl, start, rfl, fun _ hj => (body 0 _ (hbase.trans hj)).1,
    P.datedExitReady_stage_zero, fun l hl => (passed l hl).1⟩

/-- The two physical widths and the compact visit costs can all be
paid before the field. Further fixed-stage requests may depend on
the design. The ordered tests themselves use the realized system. -/
theorem exists_cut_selection (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (clock : RegisteredClockStarts a A extra) (H : Barrier)
    {τ p q maxTime : ℝ} (hτ : τ ∈ Ioc 0 (1/2048))
    (hp : 8 * Real.pi + 2 < p) (hq : 5 ≤ q) (δ Cmin : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hmax₀ : 0 < maxTime) (hmax : ∀ i, pageDate a H i - sourceEnd a i < maxTime)
    (request : ℕ → StageDesign → ℕ → Prop)
    (supply : ∀ k D, D.A = p → Cmin k ≤ D.C → ∀ᶠ j in atTop, request k D j) :
    ∃ (D : ℕ → StageDesign) (stage : ℕ → ℕ) (count : ℕ → ℝ),
      (∀ k, (D k).A = p ∧ Cmin k ≤ (D k).C) ∧ Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
    ∀ᶠ N : ℕ in atTop, (∀ j ≥ N, let k := stage j
      request k (D k) j ∧ width k (D k) (count k + 3) ≤ r j ^ (1/10 : ℝ)) ∧
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
      (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
      let x := ChartRestriction.cut (finalCut F plan o) hs hr
      ∀ {w : Field x} {f : Factors x} (sys : Canonical.BH.System w f J H),
        sys.pair = a → sys.clock.s = clock.schedule N → sigmaRate H ≤ 0.0036 →
      ∀ (hm : mesh sys.clock.s) (L : ∀ l : Live sys, QG.Scalar.Microscopic.LivePartnerLayout sys.clock.s l.val)
        {available : ℕ → StageDesign → ℕ → Prop} (tests : StageTests.{u} sys available)
        {ready : ℕ → ℕ → Prop},
        (∀ j ≥ N, available (stage j) (D (stage j)) j ∧ ready (stage j) j) →
      ∃ (W : ∀ k, StageFilling sys QG.Scalar.Binding.radiusCalibration τ k)
        (Z : Selection (A := p) (q := q) (δ := δ) (hmesh := hm) (ready := ready) W tests hmax₀)
        (P : FixedStageEarlyContacts Z.selected.signed 0 (D 0)),
        let S := Z.selected.signed
        (∀ k, (W k).count = count k) ∧ S.design = D ∧ S.tail.floor = N ∧
        S.tail.stage = stage ∧ (∀ j ≥ N, (W 0).Ready (D 0) j) ∧
        P.defaults.DatedExitReady ∧ ∀ l hl, S.tail.layout l hl = L l := by
  obtain ⟨D, stage, shell, hD, mono, cofinal, slow, late⟩ :=
    exists_original_cut_selection.{u} c clock H hτ hp hq δ Cmin hδ hmax₀ hmax request supply
  refine ⟨D, stage, fun k => (shell k).count, hD, mono, cofinal, slow, ?_⟩
  filter_upwards [late] with N hN
  refine ⟨fun j hj => ⟨(hN.1 j hj).1, (hN.1 j hj).2.1⟩, ?_⟩
  intro axes m F plan o ρ hs hr x w f sys pair same hσ hm L available tests ready supplied
  obtain ⟨W, Z, P, fixed, rest⟩ := hN.2 F plan o hs hr sys pair same hσ hm L tests
    (ready := ready) supplied
  exact ⟨W, Z, P, fun k => congrArg OriginalStage.count (fixed k), rest⟩

end QG.Scalar.Integration.RegisteredEmission
