import QG.Scalar.Integration.Placement.RegisteredCutSelection
import QG.Scalar.Integration.Placement.RegisteredCutColumns

/-! Choose the physical ports, hard waves and parity bodies before
registration. At a matching system both installed axes agree on all
the live keys of the same signed draw. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation
open Canonical.BH (sourceEnd)
open Canonical.BH.IdleLaw (Live)
open Canonical.BH.Page (pageDate)
open RegisteredClockBlocks (LineFlights)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign FixedStageEarlyContacts)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalSelectedParitySource (Selection MountedColumns)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

universe u

/-- Choose the common stages with additional design-dependent tests.
The tests hold at every live dyad before the registered field. -/
theorem exists_requested_mounted_bank (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (clock : RegisteredClockStarts a A extra) (H : Barrier)
    {τ p q maxTime : ℝ} (hτ : τ ∈ Ioc 0 (1/2048))
    (hp : 8 * Real.pi + 2 < p) (hq : 5 ≤ q) (δ Cmin : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hmax₀ : 0 < maxTime) (hmax : ∀ i, pageDate a H i - sourceEnd a i < maxTime)
    (available : ℕ → StageDesign → ℕ → Prop) (ready : ℕ → ℕ → Prop)
    (supply : ∀ k D, D.A = p → Cmin k ≤ D.C → ∀ᶠ j in atTop, available k D j)
    (hready : ∀ k, ∀ᶠ j in atTop, ready k j)
    (request : ℕ → StageDesign → ℕ → Prop)
    (pay : ∀ k D, D.A = p → Cmin k ≤ D.C → ∀ᶠ j in atTop, request k D j) :
    ∃ (D : ℕ → StageDesign) (stage : ℕ → ℕ) (shell : ℕ → OriginalStage),
      (∀ k, (D k).A = p ∧ Cmin k ≤ (D k).C) ∧ Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
    ∀ᶠ N : ℕ in atTop,
      (∀ j ≥ N, let k := stage j
        available k (D k) j ∧ ready k j ∧ request k (D k) j) ∧
    ∀ (P : LineFlights (elementaryInputs c).witness (clock.schedule N)),
      let C := contactWidth N stage (D 0) D (fun k => (shell k).count)
      ∃ (R : ShapeGrid.Family P.active 1 N) (L : ∀ t : P.Live, QG.Scalar.Microscopic.LivePartnerLayout (clock.schedule N) t.val),
      let d := fun t => contactMesh N stage (D 0) D (L t)
      ∃ (_cost : ∀ t : P.Live, C t.val.1 ≤ r t.val.1 ^ (1/10 : ℝ))
        (_entry : ∀ t : P.Live, mass t.val (RawCopies.initialIndex (d t) P.stopped) ≤ 2 * t.val.2.1)
        (M : ∀ t : P.Live, (shell (stage t.val.1)).Mounted QG.Scalar.Binding.radiusCalibration
          (contactPorts N stage D (L t) (elementaryInputs c).witness P.H P.F)
          τ (stage t.val.1) (C t.val.1)),
      (∀ t : P.Live, (d t).C < C t.val.1) ∧
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
      (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
      let x := ChartRestriction.cut (finalCut F plan o) hs hr
      ∀ {w : Field x} {f : Factors x} (sys : Canonical.BH.System w f J H),
        sys.pair = a → ∀ (same : sys.clock.s = clock.schedule N)
          (price : P.stopped = Canonical.BH.IdleLaw.stopped sys), sigmaRate H ≤ 0.0036 →
      ∀ (hm : mesh sys.clock.s) (tests : StageTests.{u} sys available),
        let eq := P.active_eq same.symm price
        let charts := R.onSystem eq
        let hf : charts.floor ≤ sys.clock.s.floor :=
          (clock.timing N).1.ge.trans_eq (congrArg Schedule.floor same.symm)
        let e (t : P.Live) : Live sys := ⟨t.val, (congrFun eq t.val) ▸ t.property⟩
        ∃ (W : ∀ k, StageFilling sys QG.Scalar.Binding.radiusCalibration τ k)
          (Z : Selection (A := p) (q := q) (δ := δ) (hmesh := hm) (ready := ready) W tests hmax₀)
          (E : FixedStageEarlyContacts Z.selected.signed 0 (D 0)),
          let S := Z.selected.signed
          (∀ k, OriginalStage.mk (W k).rate (W k).count (W k).exteriorRadius (W k).bound
            (Z.fixed k).hard = shell k) ∧ S.design = D ∧ S.tail.floor = N ∧ S.tail.stage = stage ∧
          (∀ j ≥ sys.clock.s.floor, (W 0).Ready (D 0) j) ∧ E.defaults.DatedExitReady ∧
          (P.H = sys.H → P.F = H → ∀ assigned : Assigned x f,
            ∃ cols : ∀ k, MountedColumns Z E.defaults charts 0 hf assigned k, ∀ t : P.Live,
              HEq (cols (e t)).bodyInputs.bodies.axis (M t).mount.axes.axis ∧
              HEq (cols (e t)).bodyInputs.partner.axis (M t).mount.axes.partner.axis) := by
  obtain ⟨D, stage, shell, hD, mono, tends, slow, selected⟩ :=
    exists_original_cut_selection.{u} c clock H hτ hp hq δ Cmin hδ hmax₀ hmax
      (fun k d j => available k d j ∧ ready k j ∧ request k d j)
      (fun k d hd hc => (supply k d hd hc).and ((hready k).and (pay k d hd hc)))
  refine ⟨D, stage, shell, hD, mono, tends, slow, ?_⟩
  filter_upwards [selected, ShapeGrid.eventually_family clock 1] with N hN hgrid
  refine ⟨fun j hj => (hN.1 j hj).1, ?_⟩
  intro P C
  let floor (t : P.Live) := (clock.timing N).1.ge.trans (P.floor t)
  obtain ⟨⟨R⟩, layout⟩ := hgrid P
  let L := fun t => (layout t).1.some
  refine ⟨R, L, ?_⟩
  intro d
  have cost (t : P.Live) : C t.val.1 ≤ r t.val.1 ^ (1/10 : ℝ) := by
    unfold C contactWidth
    rw [ite_eq_left (floor t)]
    exact (hN.1 _ (floor t)).2.1
  let M (t : P.Live) := (contactColumns N stage D shell P t (L t) (floor t)
    (hN.1 _ (floor t)).2.2).some
  refine ⟨cost, fun t => (layout t).2 (d t), M,
    fun t => contactMesh_bound N stage D shell P t (L t) (floor t), ?_⟩
  intro axes m F plan o ρ hs hr x w f sys pair same price hσ hm tests eq charts hf e
  have installed (l : Live sys) : QG.Scalar.Microscopic.LivePartnerLayout sys.clock.s l.val := by
    rw [same]
    exact L ⟨l.val, (congrFun eq l.val).symm ▸ l.property⟩
  obtain ⟨W, Z, E, fixed, design, first, date, base, readyExit, _⟩ :=
    hN.2 F plan o hs hr sys pair same hσ hm installed tests (ready := ready)
      (fun j hj => ⟨(hN.1 j hj).1.1, (hN.1 j hj).1.2.1⟩)
  refine ⟨W, Z, E, fixed, design, first, date, fun j hj => base j (hf.trans hj), readyExit, ?_⟩
  intro hH hF assigned
  exact installed_contactColumns F plan o hs hr Z E hτ (clock.timing N).1.symm same.symm price
    hH hF fixed design first date R L M assigned

/-- Select a single family of original mounted levels for all operating
choices at this clock. The later stationary tests can use those levels
with both interior estimates on that very assignment. -/
theorem exists_original_mounted_bank (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (clock : RegisteredClockStarts a A extra) (H : Barrier)
    {τ p q maxTime : ℝ} (hτ : τ ∈ Ioc 0 (1/2048))
    (hp : 8 * Real.pi + 2 < p) (hq : 5 ≤ q) (δ Cmin : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hmax₀ : 0 < maxTime) (hmax : ∀ i, pageDate a H i - sourceEnd a i < maxTime)
    (available : ℕ → StageDesign → ℕ → Prop) (ready : ℕ → ℕ → Prop)
    (supply : ∀ k D, D.A = p → Cmin k ≤ D.C → ∀ᶠ j in atTop, available k D j)
    (hready : ∀ k, ∀ᶠ j in atTop, ready k j) :
    ∃ (D : ℕ → StageDesign) (stage : ℕ → ℕ) (shell : ℕ → OriginalStage),
      (∀ k, (D k).A = p ∧ Cmin k ≤ (D k).C) ∧ Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P : LineFlights (elementaryInputs c).witness (clock.schedule N)),
      let C := contactWidth N stage (D 0) D (fun k => (shell k).count)
      ∃ (R : ShapeGrid.Family P.active 1 N) (L : ∀ t : P.Live, QG.Scalar.Microscopic.LivePartnerLayout (clock.schedule N) t.val),
      let d := fun t => contactMesh N stage (D 0) D (L t)
      ∃ (_cost : ∀ t : P.Live, C t.val.1 ≤ r t.val.1 ^ (1/10 : ℝ))
        (_entry : ∀ t : P.Live, mass t.val (RawCopies.initialIndex (d t) P.stopped) ≤ 2 * t.val.2.1)
        (M : ∀ t : P.Live, (shell (stage t.val.1)).Mounted QG.Scalar.Binding.radiusCalibration
          (contactPorts N stage D (L t) (elementaryInputs c).witness P.H P.F)
          τ (stage t.val.1) (C t.val.1)),
      (∀ t : P.Live, (d t).C < C t.val.1) ∧
    ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
      (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert) {ρ : ℝ} (hs : 0 < ρ)
      (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius),
      let x := ChartRestriction.cut (finalCut F plan o) hs hr
      ∀ {w : Field x} {f : Factors x} (sys : Canonical.BH.System w f J H),
        sys.pair = a → ∀ (same : sys.clock.s = clock.schedule N)
          (price : P.stopped = Canonical.BH.IdleLaw.stopped sys), sigmaRate H ≤ 0.0036 →
      ∀ (hm : mesh sys.clock.s) (tests : StageTests.{u} sys available),
        let eq := P.active_eq same.symm price
        let charts := R.onSystem eq
        let hf : charts.floor ≤ sys.clock.s.floor :=
          (clock.timing N).1.ge.trans_eq (congrArg Schedule.floor same.symm)
        let e (t : P.Live) : Live sys := ⟨t.val, (congrFun eq t.val) ▸ t.property⟩
        ∃ (W : ∀ k, StageFilling sys QG.Scalar.Binding.radiusCalibration τ k)
          (Z : Selection (A := p) (q := q) (δ := δ) (hmesh := hm) (ready := ready) W tests hmax₀)
          (E : FixedStageEarlyContacts Z.selected.signed 0 (D 0)),
          let S := Z.selected.signed
          (∀ k, OriginalStage.mk (W k).rate (W k).count (W k).exteriorRadius (W k).bound
            (Z.fixed k).hard = shell k) ∧ S.design = D ∧ S.tail.floor = N ∧ S.tail.stage = stage ∧
          (∀ j ≥ sys.clock.s.floor, (W 0).Ready (D 0) j) ∧ E.defaults.DatedExitReady ∧
          (P.H = sys.H → P.F = H → ∀ assigned : Assigned x f,
            ∃ cols : ∀ k, MountedColumns Z E.defaults charts 0 hf assigned k, ∀ t : P.Live,
              HEq (cols (e t)).bodyInputs.bodies.axis (M t).mount.axes.axis ∧
              HEq (cols (e t)).bodyInputs.partner.axis (M t).mount.axes.partner.axis) := by
  obtain ⟨D, stage, shell, hD, mono, tends, slow, late⟩ :=
    exists_requested_mounted_bank.{u} c clock H hτ hp hq δ Cmin hδ hmax₀ hmax
      available ready supply hready (fun _ _ _ => True)
      (fun _ _ _ _ => Eventually.of_forall fun _ => trivial)
  exact ⟨D, stage, shell, hD, mono, tends, slow, late.mono fun _ h => h.2⟩

end QG.Scalar.Integration.RegisteredEmission
