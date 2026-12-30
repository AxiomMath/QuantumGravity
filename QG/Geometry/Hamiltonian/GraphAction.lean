import QG.Geometry.Hamiltonian.GraphGenerator

/-! Agreement of the two action formulas, including the contribution
of a scalar source added at the same independent auxiliary fields. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

variable {c : Constants} {D : CommonReduction c}

/-- The source difference is evaluated before varying the auxiliaries.
It can depend on all the fields and multipliers. -/
theorem FirstAgreement.with_source {z : Fields} {p m : Potentials}
    (h : FirstAgreement c z p m) {f : Function3} (hf : Integrable f) :
    Integrable (fun x => firstDensity c z p m x + f x) ∧
    Integrable (fun x => z.hamiltonianDensity c p m x + f x) ∧
    (∫ x, firstDensity c z p m x + f x) = ∫ x, z.hamiltonianDensity c p m x + f x := by
  refine ⟨h.first.add hf, h.original.add hf, ?_⟩
  rw [integral_add h.first hf, integral_add h.original hf]
  exact congrArg (· + ∫ x, f x) h.eq

theorem OnGraph.weighted_action (H : OnGraph D) (y : ttData) (hy : ‖y‖ < D.radius) :
    let z := readData y.val
    let p := readPotential ((einsteinGerm c 5).solve y.val)
    let m := readPotential ((einsteinGauge c 5).correction y.val)
    Integrable (firstDensity c z p m) ∧ firstAction c z p m = adm c p := by
  have h := (H.comparison y hy).self_of_nhds
  exact ⟨h.first, h.eq.trans (potential_eq D (Z := y.val) hy ((ttData_iff _).mp y.property) _)⟩

theorem OnGraph.chart_action (H : OnGraph D) {z : Label} (hz : smallData D.radius z) :
    Integrable (firstDensity c (fields z) (D.chart.solve z) (multipliers c z)) ∧
    firstAction c (fields z) (D.chart.solve z) (multipliers c z) = D.chart.energy z := by
  have h := H.weighted_action (ttLabel z) (smallData_include hz)
  dsimp only at h
  rw [show readData (ttLabel z).val = fields z from readData_include 5 z] at h
  exact h

theorem OnGraph.action_germ (H : OnGraph D) (y : ttData) (hy : ‖y‖ < D.radius)
    {E : Type*} [TopologicalSpace E] {a : E} {P M : E → Unknown 5}
    (hp : Tendsto P (𝓝 a) (𝓝 ((einsteinGerm c 5).solve y.val)))
    (hm : Tendsto M (𝓝 a) (𝓝 ((einsteinGauge c 5).correction y.val)))
    {f : E → Function3} (hf : ∀ᶠ b in 𝓝 a, Integrable (f b)) :
    let z := readData y.val
    let p := readPotential ∘ P
    let m := readPotential ∘ M
    (fun b => ∫ x, firstDensity c z (p b) (m b) x + f b x) =ᶠ[𝓝 a]
      (fun b => ∫ x, z.hamiltonianDensity c (p b) (m b) x + f b x) := by
  intro z p m
  filter_upwards [(hp.prodMk_nhds hm).eventually (H.comparison y hy), hf] with b h hi
  exact (h.with_source hi).2.2

end QG.Geometry.Hamiltonian
