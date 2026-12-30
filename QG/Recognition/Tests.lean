import QG.Recognition.Alignment
import QG.Recognition.MixedLaws
import QG.Recognition.Generators
import QG.Recognition.JointDomains
import QG.Recognition.GraphLimits

/-! Interface tests on the exact predicates. The same setting has to work
for the vacuum, the range projection, the displacement and the signed wait. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar} {J : Identifications A C}

theorem basicRectangle (h : IsLimit A C J) (z : Label) (v : C.H.E) (r ε : ℝ) (hε : 0 < ε) :
    ∃ m, ∀ i, m ≤ A.grid.g i → m ≤ A.grid.s i →
      ‖J i (A.osc i).dyn.S.vacuum - C.D.S.vacuum‖ < ε ∧
      ‖v - J i ((J i).toContinuousLinearMap.adjoint v)‖ < ε ∧
      ‖J i ((A.osc i).dyn.S.act (.disp z) ((J i).toContinuousLinearMap.adjoint v)) -
        C.D.S.act (.disp z) v‖ < ε ∧
      ∀ t : ℝ, |t| ≤ r →
        ‖J i ((A.osc i).dyn.S.act (.wait t) ((J i).toContinuousLinearMap.adjoint v)) -
          C.D.S.act (.wait t) v‖ < ε := by
  let dates := fun t : ℝ => (fun _ : Fin 1 => t)
  have ht : IsCompact (dates '' Set.Icc (-r) r) := isCompact_Icc.image (by unfold dates; fun_prop)
  have hw := (h.products 1 [.date 0] _ ht).1 v
  apply A.grid.rectangle.mp
  filter_upwards [Metric.tendsto_nhds.mp h.grounds ε hε,
    Metric.tendsto_nhds.mp (includedWord h.products [] v) ε hε,
    Metric.tendsto_nhds.mp (includedWord h.products [.fixed (.disp z)] v) ε hε,
    Metric.tendstoUniformlyOn_iff.mp hw ε hε] with i hg hr hd hu
  rw [dist_eq_norm] at hg hd
  rw [dist_comm, dist_eq_norm] at hr
  refine ⟨hg, hr, hd, fun t ht' => ?_⟩
  have he := hu (dates t) ⟨t, abs_le.mp ht', rfl⟩
  rw [dist_zero_left] at he
  exact he

theorem operatorGraphs (h : IsLimit A C J) (z : Label) (v w : C.H.E) :
    (Graph C.D.energy.operator v w ↔
      GraphRecovery A.grid.tail J (fun i => (A.osc i).dyn.energy.operator) v w) ∧
    (Graph C.D.energy.root v w ↔
      GraphRecovery A.grid.tail J (fun i => (A.osc i).dyn.energy.root) v w) ∧
    (Graph (C.D.field z).operator v w ↔
      GraphRecovery A.grid.tail J (fun i => ((A.osc i).dyn.field z).operator) v w) :=
  ⟨energyGraphLimits h.products continuous_id v w,
    energyGraphLimits h.products Real.continuous_sqrt v w,
    fieldGraphLimits h.products z continuous_id v w⟩

theorem groundPointer (C : Continuum hbar) :
    ∃ I : Instrument C.H C.H Unit Bool, ∀ v,
      (I.event () {true}).pull 1 v = ⟪C.D.S.vacuum, v⟫_ℂ • C.D.S.vacuum := by
  have hs := measurableSet_singleton (0 : ℝ)
  exact ⟨pointer C.D.energy hs, fun v => by rw [pointerEffect, simpleProject C.D C.simple]⟩

/-- Apply all three array conclusions of the literal criterion to the same
data, and its uniqueness conclusion to the two resulting continua. -/
theorem twoChoices (hp : 0 < hbar) (h : IsLimit A C J) :
    ∃ (D : Continuum hbar) (U : Identifications A D),
      D.extended = C.extended ∧ IsLimit A D U ∧ (∀ i, Function.Surjective (U i)) ∧
      ∃! W, Intertwines C D W := by
  obtain ⟨ha, hu⟩ := criterion hbar hp
  obtain ⟨hn, hs, ho⟩ := ha A
  have ht := hn C J h
  obtain ⟨D, _, hk, hl, hD⟩ := hs _ _ ht
  obtain ⟨E, U, he, he', hE, hs'⟩ := ho _ _ (hn D _ hD)
  exact ⟨E, U, he'.trans hl, hE, hs', hu C E (he.trans hk).symm⟩

end QG.Recognition
