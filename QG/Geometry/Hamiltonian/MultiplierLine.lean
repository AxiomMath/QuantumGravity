import QG.Geometry.Hamiltonian.GeneratorIntegral

/-! Vary the lapse correction and shift along a line. Subtracting
the unit lapse recovers the decaying generator and its pairing. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

private theorem deriv_scale (r : ℝ) (f : Function3) (i : Axis) :
    partialD (r • f) i = r • partialD f i := partialD_scale r f i

private theorem deriv_unit (f : Function3) (i : Axis) :
    partialD (1 + f) i = partialD f i := by
  funext x
  change partialD (fun y => 1 + f y) i x = _
  simp only [partialD, fderiv_const_add]

private theorem hessian_scale (g : Metric3) (x : Space3) (n : Function3) (r : ℝ) :
    CurvatureChange.hessian g (1 + r • n) x = r • CurvatureChange.hessian g n x := by
  ext i j
  simp only [CurvatureChange.hessian, Matrix.of_apply, covHess, deriv_unit, deriv_scale,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, mul_sub]

private theorem raised_scale (B S : Mat3) (r : ℝ) :
    raised B (r • S) = r • raised B S := by
  ext i j
  simp only [raised, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ r,
    ← Finset.mul_sum]

private theorem dot_scale (B S : Mat3) (r : ℝ) :
    dot3 B (r • S) = r * dot3 B S := by
  rw [dot3_comm, dot3_scale, dot3_comm]

private theorem stress_scale (c : Constants) (z : Fields) (p : Potentials) (n : Function3)
    (r : ℝ) (x : Space3) :
    stress c z p (1 + r • n) x = stress c z p 1 x + r • stress c z p n x := by
  have hone : CurvatureChange.hessian (z.metric c p) 1 x = 0 := by
    simpa using hessian_scale (z.metric c p) x n 0
  simp only [stress, CurvatureChange.load, hessian_scale, hone, dot_scale, raised_scale,
    show raised (z.metric c p x)⁻¹ 0 = 0 from by ext i j; simp [raised],
    show dot3 (z.metric c p x)⁻¹ 0 = 0 from by simp [dot3], Pi.add_apply,
    Pi.one_apply, Pi.smul_apply, smul_eq_mul, zero_smul, sub_zero, add_zero]
  module

private theorem metricLie_scale (g : Metric3) (V : Vector3) (r : ℝ) (x : Space3) :
    metricLie g (r • V) x = r • metricLie g V x := by
  ext i j
  simp only [metricLie, Matrix.of_apply, lieMetric, deriv_scale, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem momentumLie_scale (P : Metric3) (V : Vector3) (r : ℝ) (x : Space3) :
    momentumLie P (r • V) x = r • momentumLie P V x := by
  ext i j
  simp only [momentumLie, Matrix.of_apply, deriv_scale, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem flow_scale (g : Metric3) (z : Fields) (n : Function3) (V : Vector3) (r : ℝ) :
    scalarFlow g z (1 + r • n) (r • V) =
      scalarFlow g z 1 0 + r • scalarFlow g z n V := by
  funext i x
  simp only [scalarFlow, Pi.add_apply, Pi.one_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pairing_line {c : Constants} {z : Fields} {p : Potentials} {n : Function3} {V : Vector3}
    (H : RegularState c z p) (hn : ContDiff ℝ 2 n) (hv : Current V)
    (r : ℝ) (x : Space3) (d : Direction) :
    pairing (generator c z p (1 + r • n) (r • V) x) d =
      pairing (generator c z p 1 0 x) d + r * pairing (generator c z p n V x) d := by
  have h₁ : Current (scalarFlow (z.metric c p) z 1 0) :=
    scalarFlow_smooth H contDiff_const (fun _ => contDiff_const)
  have h₂ := scalarFlow_smooth H hn hv
  have hm : metricLie (z.metric c p) 0 x = 0 := by
    simpa using metricLie_scale (z.metric c p) V 0 x
  have hp : momentumLie (z.momentum c p) 0 x = 0 := by
    simpa using momentumLie_scale (z.momentum c p) V 0 x
  simp only [pairing, generator, metricLie_scale, momentumLie_scale, stress_scale,
    flow_scale, h₁.div_add (h₂.scale r), div_scale, hm, hp, dot3_add_left, dot3_sub_left,
    dot3_scale, Pi.add_apply, Pi.one_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    zero_mul, Finset.sum_const_zero, mul_assoc r, ← Finset.mul_sum,
    show ∀ M : Mat3, dot3 0 M = 0 from fun M => by simp [dot3]]
  ring

end QG.Geometry.Hamiltonian
