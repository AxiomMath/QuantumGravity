import QG.Geometry.Constraints.Pressure
import QG.Geometry.Constraints.LapseStress
import QG.Geometry.Constraints.HamiltonianChange

/-! The local vector of Volume I, with gauge trace and shift computed at fixed multipliers.
The component order is h, Π, φ, π. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

structure Direction where
  metric : Mat3
  momentum : Mat3
  phi : ℝ
  pi : ℝ

def pairing (X Y : Direction) : ℝ :=
  dot3 X.metric Y.momentum - dot3 X.momentum Y.metric + X.phi * Y.pi - X.pi * Y.phi

def stress (c : Constants) (z : Fields) (p : Potentials) (N : Function3) (x : Space3) :=
  let h := z.metric c p
  let P := z.momentum c p x
  (Real.sqrt (h x).det / c.gamma) • CurvatureChange.load h N x +
    N x • pressure c.gamma (h x) P (z.pi x) (fun k => partialD z.phi k x)

def generator (c : Constants) (z : Fields) (p : Potentials) (N : Function3)
    (V : Vector3) (x : Space3) : Direction where
  metric := N x • speed c.gamma (z.metric c p x) (z.momentum c p x) +
    metricLie (z.metric c p) V x
  momentum := momentumLie (z.momentum c p) V x - stress c z p N x
  phi := N x * (z.pi x / Real.sqrt (z.metric c p x).det) + ∑ i, V i x * partialD z.phi i x
  pi := divergence (scalarFlow (z.metric c p) z N V) x

private theorem trace_hess (B H : Mat3) (i : Axis) :
    (dot3 B H • B - raised B H) i i =
    ∑ k, ∑ l, (B i i * B k l - B i k * B i l) * H k l := by
  simp only [dot3, raised, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem stress_diagonal (c : Constants) (z : Fields) (p : Potentials) (N : Function3)
    (i : Axis) (x : Space3) :
    stress c z p N x i i =
      N x * unitStress c z p i x + lapsePrincipal c (z.metric c p) N i x := by
  simp only [stress, CurvatureChange.load, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    trace_hess, pressure, unitStress, lapsePrincipal]
  simp only [raised_dyad, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [square, gradPair, raised, CurvatureChange.hessian, Matrix.of_apply]
  ring

theorem metric_component (c : Constants) (z : Fields) (p : Potentials) (N : Function3)
    (V : Vector3) (i j : Axis) (x : Space3) :
    (generator c z p N V x).metric i j = metricRate c z p N V i j x := by
  simp only [generator, metricRate, normalSpeed, speed, metricLie, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

theorem momentum_trace (c : Constants) (z : Fields) (p : Potentials) (N : Function3)
    (V : Vector3) (x : Space3) :
    (generator c z p N V x).momentum.trace = gaugeTrace c z p N V x := by
  simp only [generator, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, stress_diagonal]
  rfl

theorem metric_div (c : Constants) (z : Fields) (p : Potentials) (N : Function3)
    (V : Vector3) (i : Axis) (x : Space3) :
    (∑ j, partialD (fun y => traceFree (generator c z p N V y).metric i j) j x) =
      gaugeShift c z p N V i x := by
  simp only [traceFree, Matrix.of_apply, metric_component]
  rfl

end QG.Geometry.Hamiltonian
