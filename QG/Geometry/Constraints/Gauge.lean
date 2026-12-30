import QG.Geometry.Constraints.Weights

/-! Flat gauge, TT submodule and the ADM divergence. Indices of the trace
and divergence in the gauge are Euclidean throughout. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

theorem gamma_pos (c : Constants) : 0 < c.gamma := by
  unfold Constants.gamma
  exact mul_pos (by positivity) c.gravity

theorem kappa_pos (c : Constants) : 0 < c.kappa :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (gamma_pos c))

theorem kappa_sq (c : Constants) : c.kappa ^ 2 = 2 * c.gamma :=
  Real.sq_sqrt (mul_pos (by norm_num) (gamma_pos c)).le

theorem gamma_div_kappa (c : Constants) : c.gamma / c.kappa = c.kappa / 2 := by
  rw [div_eq_div_iff (kappa_pos c).ne' (by norm_num), ← pow_two, kappa_sq, mul_comm]

/-- The span in Oscillators consists of fields satisfying the original
three pointwise identities. -/
theorem tt_spec (q : TT) :
    (∀ i j, q.val i j = q.val j i) ∧ (∀ x, ∑ i, q.val i i x = 0) ∧
      (∀ j x, ∑ i, partialD (q.val i j) i x = 0) := by
  rcases q with ⟨q, hq⟩
  change (∀ i j, q i j = q j i) ∧ (∀ x, ∑ i, q i i x = 0) ∧
    (∀ j x, ∑ i, testD i (q i j) x = 0)
  induction hq using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨fun i j => ?_, fun z => ?_, fun j z => ?_⟩
    · simp only [Pi.add_apply, hx.1 i j, hy.1 i j]
    · simp [Finset.sum_add_distrib, hx.2.1, hy.2.1]
    · simp [Finset.sum_add_distrib, hx.2.2, hy.2.2]
  | smul r x _ hx =>
    refine ⟨fun i j => ?_, fun z => ?_, fun j z => ?_⟩
    · simp only [Pi.smul_apply, hx.1 i j]
    · simp [← Finset.mul_sum, hx.2.1]
    · simp [← Finset.mul_sum, hx.2.2]

theorem tt_trace (q : TT) : ∑ i, q.val i i = 0 := by
  ext x
  rw [sum_apply]
  exact (tt_spec q).2.1 x

theorem tt_div (q : TT) (j : Axis) : ∑ i, testD i (q.val i j) = 0 := by
  ext x
  rw [sum_apply]
  exact (tt_spec q).2.2 j x

theorem partialD_scale (r : ℝ) (f : Function3) (i : Axis) :
    partialD (fun x => r * f x) i = fun x => r * partialD f i x := by
  funext x
  change fderiv ℝ (r • f) x (axis i) = _
  rw [fderiv_const_smul_field]
  rfl

theorem partialD_sum {ι : Type*} (s : Finset ι) {f : ι → Function3}
    {x : Space3} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (a : Axis) :
    partialD (fun y => ∑ i ∈ s, f i y) a x = ∑ i ∈ s, partialD (f i) a x := by
  simp only [partialD, fderiv_fun_sum hf, sum_apply]

variable (c : Constants) (z : Label) (p : Potentials) (x : Space3)

theorem metric_symmetric (i j : Axis) : metric c z p x i j = metric c z p x j i := by
  simp only [metric, Matrix.of_apply, kr, (tt_spec z.1.1).1 i j, eq_comm (a := i) (b := j)]

theorem piTensor_symmetric (i j : Axis) : piTensor c z p x i j = piTensor c z p x j i := by
  simp only [piTensor, Matrix.of_apply, kr, (tt_spec z.2.1).1 i j, eq_comm (a := i) (b := j)]
  ring

theorem trace_metric : ∑ i, metric c z p x i i = 3 * (1 + p.u x) := by
  simp [metric, kr, Finset.sum_add_distrib, ← Finset.mul_sum, (tt_spec z.1.1).2.1, Axis]
  ring

theorem trace_piTensor : ∑ i, piTensor c z p x i i = 0 := by
  simp [piTensor, kr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    (tt_spec z.2.1).2.1, Axis]
  ring

/-- Euclidean trace-free projection. -/
def traceFree (A : Mat3) : Mat3 :=
  Matrix.of fun i j => A i j - kr i j * (∑ k, A k k) / 3

theorem traceFree_metric (i j : Axis) :
    traceFree (metric c z p x) i j = c.kappa * z.1.1.val i j x := by
  rw [traceFree, Matrix.of_apply, trace_metric, metric, Matrix.of_apply]
  ring

theorem gauge_div (j : Axis) :
    ∑ i, partialD (fun y => traceFree (metric c z p y) i j) i x = 0 := by
  simp_rw [traceFree_metric, partialD_scale, ← Finset.mul_sum, (tt_spec z.1.1).2.2, mul_zero]

theorem metric_pos {c : Constants} {z : Label} {p : Potentials} (h : Constraints c z p)
    (x : Space3) : (metric c z p x).PosDef := by
  have hi : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  simpa only [sub_add_cancel] using (h x).1.1.add hi

theorem metric_det_pos {c : Constants} {z : Label} {p : Potentials} (h : Constraints c z p)
    (x : Space3) : 0 < (metric c z p x).det :=
  (metric_pos h x).det_pos

theorem metric_partial (hu : DifferentiableAt ℝ p.u x) (i j a : Axis) :
    partialD (fun y => metric c z p y i j) a x =
      kr i j * partialD p.u a x + c.kappa * partialD (z.1.1.val i j) a x := by
  have hq : DifferentiableAt ℝ (z.1.1.val i j) x := SchwartzMap.differentiableAt _
  have hu' := (hu.const_add 1).mul_const (kr i j)
  simp only [metric, Matrix.of_apply, partialD, fderiv_fun_add hu' (hq.const_mul _),
    fderiv_mul_const (hu.const_add 1), fderiv_const_mul hq,
    fderiv_const_add, add_apply, smul_apply]
  simp

/-- The Euclidean vector contracted with the outward normal in the ADM flux. -/
def admVector (h : Metric3) (i : Axis) : Function3 := fun x =>
  (∑ j, partialD (fun y => h y i j) j x) -
    partialD (fun y => ∑ j, h y j j) i x

theorem admVector_metric (hu : DifferentiableAt ℝ p.u x) (i : Axis) :
    admVector (metric c z p) i x = -2 * partialD p.u i x := by
  have hdiv : ∑ j, partialD (z.1.1.val i j) j x = 0 := by
    simpa only [(tt_spec z.1.1).1 i] using (tt_spec z.1.1).2.2 i x
  unfold admVector
  simp_rw [metric_partial c z p x hu, trace_metric, partialD_scale]
  simp [kr, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv]
  simp only [partialD, fderiv_const_add]
  ring

theorem admVector_div (hu : Differentiable ℝ p.u) :
    ∑ i, partialD (admVector (metric c z p) i) i x = -2 * grad2 p.u x := by
  have he (i : Axis) : admVector (metric c z p) i = fun y => -2 * partialD p.u i y :=
    funext fun y => admVector_metric c z p y (hu y) i
  simp_rw [he, partialD_scale, ← Finset.mul_sum]
  rfl

end QG.Geometry
