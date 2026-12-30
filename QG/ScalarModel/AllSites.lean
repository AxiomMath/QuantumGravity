import QG.ScalarModel.WordFit

/-! The fixed-site empty word and the subsequent count limit are different projections. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {U : Placement r C}

def GroundAt (r : Regulator c) (a : Site) :=
  Tendsto (fun m => (r.law a (some m)).dyn.S.vacuum) (degreeTail a r.series)
    (𝓝 (r.law a none).dyn.S.vacuum)

theorem fixedGround (a : Site) (h : FixedDegreeLimit r a) : GroundAt r a := by
  let p : Params 0 := fun i => Fin.elim0 i
  let y := (p,(0 : Fin 0 → ℝ))
  rw [GroundAt, Metric.tendsto_nhds]
  intro ε hε
  have e := h.2.2.2 0 [] [] [] [] {y} isCompact_singleton ε hε
  refine e.mono fun m hm => ?_
  obtain ⟨u, v, x, z, b, b', hu, _, hx, _, d, _⟩ := hm y (Set.mem_singleton y)
  simp only [ColumnAt, List.map_nil, QG.Targets.Evaluates] at hu hx
  rw [dist_eq_norm, hu, hx]
  exact d

theorem twoRemovals (h : FullFit r C U) :
    (∀ a, GroundAt r a) ∧ ∀ bg bs, CountLimits r C U bg bs (fun _ => none) :=
  ⟨fun a => fixedGround a (h.iterated.2.1 a),h.iterated.2.2⟩

end QG.ScalarModel
