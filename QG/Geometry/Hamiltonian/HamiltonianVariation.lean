import QG.Geometry.Hamiltonian.GeneratorVariation

/-! The coefficient to be integrated in the first variation. Derivatives
of the connection and of the metric Lie derivative drop out. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

variable {c : Constants} {z : ℝ → Fields} {p : ℝ → Potentials}
  {V : Vector3} {x : Space3} (L : CurveAt c z p V x) (N : Function3)
  (H : RegularState c (z 0) (p 0))

include L H

private theorem kinetic_variation :
    let w := z 0
    let g := w.metric c (p 0) x
    let P := w.momentum c (p 0) x
    let a := fun i => partialD w.phi i x
    let v := Real.sqrt g.det
    let d := direction c z p x
    HasDerivAt (fun t => (z t).kinetic c (p t) x - w.kinetic c (p 0) x)
      (dot3 (pressure c.gamma g P (w.pi x) a) d.metric +
        dot3 (speed c.gamma g P) d.momentum + w.pi x / v * d.pi +
        v * ∑ i, (∑ j, g⁻¹ i j * a j) * gradChange z x i) 0 := by
  have hd := kinetic_deriv (a := fun t i => partialD (z t).phi i x)
    (b := gradChange z x) c.gamma L.metric L.momentum
    (H.metric.symm x) (H.symmetric x) (H.metric.pos x) L.pi
    (fun i => (L.gradient i).hasDerivAt)
  exact hd.sub_const _

set_option maxHeartbeats 500000 in
theorem difference_deriv :
    HasDerivAt (fun t => difference c (z t) (z 0) (p t) (p 0) N V x)
      (pairing (generator c (z 0) (p 0) N V x) (direction c z p x)) 0 := by
  have hk := (kinetic_variation L H).const_mul (N x)
  have hr := (CurvatureChange.difference_deriv L.metric (H.metric.symm x)
    (H.metric.pos x) L.christoffel N).div_const c.gamma
  have hp := dot_change (A := fun t => metricLie ((z t).metric c (p t)) V x)
    L.lie L.momentum
  have hg := dot_change_const (momentumLie ((z 0).momentum c (p 0)) V x) L.metric
  have ht := scalarTerm_deriv L N
  have hd := (((hk.fun_sub hr).fun_add hp).fun_sub hg).fun_add ht
  convert hd using 1
  · rfl
  simp only [pairing, generator, stress, dot3_add_left, dot3_sub_left, dot3_scale]
  ring

end QG.Geometry.Hamiltonian
