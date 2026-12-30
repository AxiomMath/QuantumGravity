import QG.Scalar.Integration.Emission.RegisteredDrawDyad

/-! One cofinal refinement chosen before the field, including the
terminal launch and all fixed-stage tests requested at this design. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH.IdleLaw (Live)
open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening QG.Scalar.Microscopic.PhysicalShapeDemand
open QG.Scalar.Evaporation.TerminalSignedTable (success StageTests)
open QG.Scalar.Evaporation.TerminalSparseDebit (sparseDebit_pos)
open private RoundedDyad.ext_selected from QG.Scalar.BlackHoles.Microscopic.Residence.RoundedDyadTable

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

universe u

/-- At a sufficiently late clock floor the signed selection covers
every live key. The caller may fix the layouts and all original tests
after the stages. Both launch estimates use that very selection. -/
theorem exists_draw_stages (F : Barrier) {A q : ℝ} (δ Cmin : ℕ → ℝ)
    (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q) (hδ : ∀ k, 0 < δ k) :
    ∃ D : ℕ → StageDesign, (∀ k, (D k).A = A ∧ Cmin k ≤ (D k).C) ∧
    ∀ ready : ℕ → ℕ → Prop, (∀ k, ∀ᶠ j in atTop, ready k j) →
    ∃ stage : ℕ → ℕ, Monotone stage ∧ Tendsto stage atTop atTop ∧
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε) ∧
    ∀ᶠ N : ℕ in atTop, (∀ j ≥ N, ready (stage j) j ∧ (D (stage j)).C ≤ r j ^ (1/5 : ℝ)) ∧
    ∀ {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
      (B : Canonical.BH.System w f J F), sigmaRate F ≤ 0.0036 →
      ∀ hmesh : mesh B.clock.s, N ≤ B.clock.s.floor →
      (∀ j ≥ B.clock.s.floor, 1/2 ≤ B.clock.s.ζ j * r j) →
    ∀ (L : ∀ l : Live B, LivePartnerLayout B.clock.s l.val)
      {available : ℕ → StageDesign → ℕ → Prop} (tests : StageTests.{u} B available),
      (∀ j ≥ B.clock.s.floor, available (stage j) (D (stage j)) j) →
    ∃ U : FullSignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready,
      let S := U.signed
      S.design = D ∧ S.debit = timedDebit ∧
      S.tail.floor = B.clock.s.floor ∧ S.tail.stage = stage ∧
      (∀ j ≥ S.tail.floor, (D (stage j)).datedExitReady B (stage j) j) ∧
      ∀ (l : Live B) (hl : S.tail.floor ≤ l.val.1),
        S.tail.layout l hl = L l ∧ success tests (S.tail.select l hl).val := by
  choose D hD hmin htest using fun k =>
    exists_timed_design.{u} F k q (Cmin k) hA (hδ k)
  refine ⟨D, fun k => ⟨hD k, hmin k⟩, ?_⟩
  intro ready hready
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hr
  have fixed (k : ℕ) := ((hready k).and (ht.eventually_ge_atTop (D k).C)).and
    ((htest k).and (eventually_full_draw.{u} D δ k hq))
  obtain ⟨stage, mono, cofinal, _, sub, late⟩ := exists_stationaryStages _ fixed
  refine ⟨stage, mono, cofinal, sub, ?_⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp late
  filter_upwards [eventually_ge_atTop j₀] with N hN
  refine ⟨fun j hj => (hj₀ j (hN.trans hj)).1, ?_⟩
  intro c x w f J B hσ hmesh floor step L available tests hav
  let accept := terminalDateBudget (B := B) D δ timedDebit
  have pay (j : ℕ) (hj : B.clock.s.floor ≤ j) := hj₀ j (hN.trans (floor.trans hj))
  have draw (j : ℕ) (hj : B.clock.s.floor ≤ j) := (pay j hj).2.2 B hσ hmesh (step j hj)
    ((pay j hj).2.1 B) (fun l => L l.val) tests (hav j hj)
  choose W layout full passed using draw
  let T : RoundedTail D accept :=
    ⟨B.clock.s.floor, stage, mono, cofinal, sub,
      fun l hl => (W l.val.1 hl).layout ⟨l, rfl⟩,
      fun l hl => (W l.val.1 hl).select ⟨l, rfl⟩,
      fun j hj _ ha _ hb => partnerSettingCode_injective ha.1 hb.1
        (ha.2.trans hb.2.symm) (hmesh.2.2 _).1 (ha.2.symm ▸ step j hj),
      fun l hl => (((pay l.val.1 hl).2.1 B).2 l rfl _).2.1⟩
  have hW (j : ℕ) (hj : T.floor ≤ j) : T.dyad D accept j hj = W j hj := by
    apply RoundedDyad.ext_selected
    · funext l
      obtain ⟨l, rfl⟩ := l
      rfl
    · rintro ⟨l, rfl⟩
      rfl
  have selected (j : ℕ) (hj : T.floor ≤ j) :
      FullSignedSelection.{u} D (fun _ => 1/16) δ timedDebit hmesh q (stage j) j
        (T.dyad D accept j hj) := by
    rw [hW]
    exact full j hj
  let S : SignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready :=
    ⟨D, timedDebit, fun k => ⟨hD k, sparseDebit_pos (Records.refiningMesh k).positive.2.2.2.2.2.1⟩,
      T, fun j hj => ⟨(pay j hj).1.1, (selected j hj).toSignedSelection⟩⟩
  let U : FullSignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready :=
    ⟨S, selected, by
      rintro j hj ⟨l, rfl⟩
      exact (passed _ hj ⟨l, rfl⟩).2⟩
  exact ⟨U, rfl, rfl, rfl, rfl, fun j hj => ((pay j hj).2.1 B).1,
    fun l hl => ⟨congrFun (layout _ hl) ⟨l, rfl⟩, passed _ hl ⟨l, rfl⟩⟩⟩

end QG.Scalar.Integration.RegisteredEmission
