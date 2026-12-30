import QG.Scalar.Scattering.Collision.Occupation.MarkedLorentz
import QG.Scalar.Fields.Returns.Laws.RareSymbol

/-! Evaluation of covariant polarizations on real four-vectors. The same
evaluation on a pair of null-screen tests determines the time gauge, and
on two copies of a hard leg determines its soft factor. -/

noncomputable section
open scoped Matrix InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson
open QG.Scalar.Fields (transverse inner_transverse real_inner_sum)
open private project_apply from QG.Scalar.Fields.Returns.Laws.RareSymbol

private def slotValue (T : CTensor) (p q : Four) : ℂ :=
  ((fun i => (at4 p i : ℂ)) ᵥ* T) ⬝ᵥ (fun i => (at4 q i : ℂ))

private theorem slotValue_sum (T : CTensor) (p q : Four) :
    slotValue T p q =
      ∑ j, ∑ i, (at4 p i : ℂ) * T i j * (at4 q j : ℂ) := by
  simp only [slotValue, Matrix.vecMul, dotProduct, Finset.sum_mul]

private theorem slotValue_lorentz (A : Lorentz) (u : Mode) (p q : Four) :
    slotValue (lorentzMode A u).1 (A.L p) (A.L q) = slotValue u.1 p q := by
  unfold slotValue lorentzMode
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
    ← Matrix.dotProduct_mulVec, lorentzInverseMatrix_mulVec_coordinates,
    lorentzInverseMatrix_mulVec_coordinates]

private def slotContract (g : Index → ℂ) (p : Four) : ℂ :=
  ∑ i, (at4 p i : ℂ) * g i

private theorem slotContract_null (k p : Four) :
    slotContract (nullCovector k) p = (minkowski k p : ℂ) := by
  rw [slotContract, Fin.sum_univ_succ]
  simp only [nullCovector_zero, nullCovector_succ, at4, Fin.cases_zero, Fin.cases_succ,
    minkowski, real_inner_sum, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_sum, mul_comm (p.2 _ : ℂ), mul_comm (p.1 : ℂ)]

private theorem slotValue_gauge (k : Four) (g : Index → ℂ) (p q : Four) :
    slotValue (gaugeTensor k g) p q =
      (minkowski k p : ℂ) * slotContract g q + slotContract g p * (minkowski k q : ℂ) := by
  rw [slotValue_sum, ← slotContract_null, ← slotContract_null]
  simp only [slotContract, gaugeTensor, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem ttBasis_bilinear (k x y : Space3) (a b : Axis) :
    (∑ j, ∑ i, x i * ttBasisCoeff k i j a b * y j) =
      (transverse k x a * transverse k y b + transverse k x b * transverse k y a -
        Project k a b * ⟪transverse k x, y⟫_ℝ) / 2 := by
  have h (i j : Axis) :
      x i * ttBasisCoeff k i j a b * y j =
        ((Project k a i * x i) * (Project k b j * y j) +
         (Project k b i * x i) * (Project k a j * y j) -
         (Project k j i * x i) * (Project k a b * y j)) / 2 := by
    rw [ttBasisCoeff, project_symm k i a, project_symm k i b, project_symm k i j,
      project_symm k j a, project_symm k j b]
    ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, project_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum, project_apply, project_apply, real_inner_sum]
  simp_rw [Finset.mul_sum, mul_left_comm (transverse k x _ : ℝ) (Project k a b)]

private theorem slotValue_tt (k : Space3) (a b : Axis) (p q : Four) :
    slotValue (basisMode k (tt a b)).1 p q =
      (((transverse k p.2 a * transverse k q.2 b + transverse k p.2 b * transverse k q.2 a -
        Project k a b * ⟪transverse k p.2, q.2⟫_ℝ) / 2 : ℝ) : ℂ) := by
  change slotValue (spatialPolarization (TTproject k (symmetricBasis a b))).1 p q = _
  rw [slotValue_sum, ← ttBasis_bilinear]
  simp only [Fin.sum_univ_succ (n := 3), spatialPolarization, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, at4,
    Complex.ofReal_sum, Complex.ofReal_mul, ttBasis_apply]

private def screenTest (k : Space3) (i : Axis) : Four :=
  (k i / ‖k‖, axis i)

private theorem screenTest_orthogonal {k : Space3} (hk : k ≠ 0) (i : Axis) :
    minkowski (nullVec k) (screenTest k i) = 0 := by
  simp [minkowski, nullVec, screenTest, axis, EuclideanSpace.inner_single_right]
  field_simp [norm_ne_zero_iff.mpr hk]
  ring

private theorem slotValue_test {k : Space3} (hk : k ≠ 0) (T : CTensor)
    (hT : CovariantScreen (nullVec k) T) (i j : Axis) :
    slotValue T (screenTest k i) (screenTest k j) =
      spatialRepresentative (nullVec k) T i.succ j.succ := by
  let S := spatialRepresentative (nullVec k) T
  have hS := spatialRepresentative_covariantScreen _ (minkowski_null_self k) _ hT
  have h0 (a : Index) : S 0 a = 0 :=
    spatialRepresentative_zero_left _ (norm_ne_zero_iff.mpr hk) T a
  have h1 (a : Index) : S a 0 = 0 := (hS.1 a 0).trans (h0 a)
  have he : slotValue S (screenTest k i) (screenTest k j) =
      slotValue T (screenTest k i) (screenTest k j) := by
    have hg := slotValue_gauge (nullVec k) (timeGaugeVector (nullVec k) T)
      (screenTest k i) (screenTest k j)
    rw [screenTest_orthogonal hk, screenTest_orthogonal hk, Complex.ofReal_zero,
      mul_zero, zero_mul, zero_add] at hg
    rw [← sub_zero (slotValue T _ _), ← hg]
    simp only [slotValue_sum, S, spatialRepresentative, Matrix.sub_apply, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
  have hAxis (a b : Axis) : (axis a b : ℂ) = if b = a then 1 else 0 := by
    by_cases h : b = a <;> simp [axis, PiLp.single_apply, h]
  rw [← he, slotValue_sum]
  simp only [Fin.sum_univ_succ (n := 3), h0, h1, at4, screenTest, Fin.cases_succ, hAxis]
  simp [ite_mul, mul_ite]
  rfl

end QG.Scalar.Scattering
