import QG.Geometry.Hamiltonian.ProjectedForce
import QG.Geometry.Hamiltonian.CurvatureEuler
import QG.Geometry.Constraints.FrameConstraints

/-! Tensor products and scalar derivatives in the L² pairings of E₃. -/

noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

def productTensor (q p : TT) : TensorTest :=
  fun i j => ∑ k, multiplyTest (q.val i k) (p.val k j)

theorem productTensor_apply (q p : TT) (x : Space3) (i j : Axis) :
    productTensor q p i j x = (tensorAt q x * tensorAt p x) i j := by
  simp only [productTensor, _root_.sum_apply, multiplyTest_apply, tensorAt, Matrix.mul_apply,
    Matrix.of_apply]

private theorem contraction_pair (q : TT) (A : TensorTest) :
    Integrable (fun x => dot3 (tensorAt q x) (testMatrix A x)) ∧
    ⟪tensorL2 q.val, tensorL2 A⟫_ℝ = ∫ x, dot3 (tensorAt q x) (testMatrix A x) := by
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_,
    tensorL2_inner _ _⟩
  exact ((q.val i j).memLp 2 volume).integrable_mul ((A i j).memLp 2 volume)

theorem productTensor_pair (q p r : TT) :
    Integrable (fun x => (tensorAt q x * tensorAt p x * tensorAt r x).trace) ∧
    ⟪tensorL2 q.val, tensorL2 (productTensor p r)⟫_ℝ =
      ∫ x, (tensorAt q x * tensorAt p x * tensorAt r x).trace := by
  have he (x : Space3) : dot3 (tensorAt q x) (testMatrix (productTensor p r) x) =
      (tensorAt q x * tensorAt p x * tensorAt r x).trace := by
    have h : testMatrix (productTensor p r) x = tensorAt p x * tensorAt r x :=
      Matrix.ext (productTensor_apply p r x)
    rw [h, dot3_trace, tensorAt_symm q x, Matrix.mul_assoc]
  rw [← funext he]
  exact contraction_pair ..

theorem productTensor_cycle (q p r : TT) :
    ⟪tensorL2 q.val, tensorL2 (productTensor p r)⟫_ℝ =
      ⟪tensorL2 r.val, tensorL2 (productTensor q p)⟫_ℝ := by
  rw [(productTensor_pair ..).2, (productTensor_pair ..).2]
  exact integral_congr_ae (.of_forall fun _ => trace_mul_cycle ..)

theorem gradientOuter_pair (q : TT) (f g : Test) :
    Integrable (fun x => ∑ i, ∑ j, q.val i j x * partialD f i x * partialD g j x) ∧
    ⟪tensorL2 q.val, tensorL2 (gradientOuter f g)⟫_ℝ =
      ∫ x, ∑ i, ∑ j, q.val i j x * partialD f i x * partialD g j x := by
  simpa only [dot3, testMatrix, tensorAt, Matrix.of_apply, gradientOuter, multiplyTest_apply,
    testD_apply, mul_assoc] using contraction_pair q (gradientOuter f g)

theorem gradientOuter_swap (q : TT) (f g : Test) :
    ⟪tensorL2 q.val, tensorL2 (gradientOuter f g)⟫_ℝ =
      ⟪tensorL2 q.val, tensorL2 (gradientOuter g f)⟫_ℝ := by
  rw [(gradientOuter_pair ..).2, (gradientOuter_pair ..).2]
  congr 1
  funext x
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(tt_spec q).1 i j]
  ring

def scalarDivergence (q : TT) (f : Test) : Test :=
  ∑ i, testD i (∑ j, multiplyTest (q.val i j) (testD j f))

theorem scalarDivergence_apply (q : TT) (f : Test) (x : Space3) :
    scalarDivergence q f x = ∑ i, partialD
      (fun y => ∑ j, q.val i j y * partialD f j y) i x := by
  have he (i : Axis) : ⇑(∑ j, multiplyTest (q.val i j) (testD j f)) =
      fun y => ∑ j, q.val i j y * partialD f j y := by
    funext y
    simp only [_root_.sum_apply, multiplyTest_apply, testD_apply]
  simp only [scalarDivergence, _root_.sum_apply, testD_apply, he]

theorem gradientOuter_ibp (q : TT) (f g : Test) :
    ⟪tensorL2 q.val, tensorL2 (gradientOuter g f)⟫_ℝ =
      -⟪scalarL2 (scalarDivergence q f), scalarL2 g⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, tensorL2_apply, scalarDivergence,
    map_sum, sum_inner, ← testL2_ibp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gradientOuter, scalarTriple, real_inner_comm, scalarTriple]
  congr 1
  funext x
  ring

theorem cubic_pairing (c : Constants) (z : Label) :
    cubicEnergy c z = c.kappa *
      (⟪tensorL2 z.1.1.val, tensorL2 (productTensor z.2.1 z.2.1)⟫_ℝ -
       ⟪tensorL2 z.1.1.val, tensorL2 (gradientOuter z.1.2 z.1.2)⟫_ℝ / 2 -
       2 * ∫ x, curvCoeff 3 z.1.1 x) := by
  obtain ⟨hp, he⟩ := productTensor_pair z.1.1 z.2.1 z.2.1
  obtain ⟨hf, hφ⟩ := gradientOuter_pair z.1.1 z.1.2 z.1.2
  have hR : Integrable (curvCoeff 3 z.1.1) := by
    rw [← curvaturePolynomial_tt]
    exact (curvature_euler _).1
  rw [he, hφ, ← integral_const_mul, ← integral_div,
    ← integral_sub hp (hf.div_const 2), ← integral_sub (hp.sub' (hf.div_const 2))
      (hR.const_mul 2), ← integral_const_mul]
  rfl

end QG.Geometry
