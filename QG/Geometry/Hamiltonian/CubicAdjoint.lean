import QG.Geometry.Hamiltonian.DifferentialPolynomial
import QG.Geometry.Constraints.TestProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! First variations of cubic integrals of Schwartz functions. The
derivative is represented by a Schwartz tensor after moving every
derivative of the variation by integration by parts. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel Approximation

theorem pair_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u

theorem bilinear_derivative {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : U →ₗ[ℝ] U →ₗ[ℝ] V)
    (u x v y : U) :
    HasDerivAt (fun t : ℝ => B (u + t • x) (v + t • y)) (B u y + B x v) 0 := by
  have h := pair_derivative (B u v) (B u y)
  have k := pair_derivative (B x v) (B x y)
  have he (t : ℝ) : B (u + t • x) (v + t • y) =
      (B u v + t • B u y) + t • (B x v + t • B x y) := by
    rw [map_add B, map_smul B, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_add, map_smul, map_smul]
  simp_rw [he]
  simpa only [zero_smul, one_smul, zero_add, add_zero] using
    h.fun_add ((hasDerivAt_id' (0 : ℝ)).fun_smul k)

private def productL2 : Test →ₗ[ℝ] Test →ₗ[ℝ] RealL2 where
  toFun f := scalarL2.toLinearMap.comp (multiplyTest f)
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp

theorem scalarTriple (f g h : Test) :
    ⟪scalarL2 f, scalarL2 (multiplyTest g h)⟫_ℝ = ∫ x, f x * g x * h x := by
  change ⟪f.toLp 2 volume, (multiplyTest g h).toLp 2 volume⟫_ℝ = _
  rw [inner_test]
  simp only [multiplyTest_apply, mul_assoc]

private theorem triple_derivative (f g h a b c : Test) :
    HasDerivAt (fun t : ℝ => ∫ x, (f + t • a) x * (g + t • b) x * (h + t • c) x)
      (⟪scalarL2 a, scalarL2 (multiplyTest g h)⟫_ℝ +
       ⟪scalarL2 b, scalarL2 (multiplyTest h f)⟫_ℝ +
       ⟪scalarL2 c, scalarL2 (multiplyTest f g)⟫_ℝ) 0 := by
  have hd := (pair_derivative (scalarL2 f) (scalarL2 a)).inner ℝ
    (bilinear_derivative productL2 g b h c)
  have he (u v : Test) : productL2 u v = scalarL2 (multiplyTest u v) := rfl
  simp only [he, zero_smul, add_zero, inner_add_right] at hd
  simp_rw [← scalarTriple, map_add scalarL2 f, map_smul scalarL2]
  convert hd using 1
  have hb : ⟪scalarL2 f, scalarL2 (multiplyTest b h)⟫_ℝ =
      ⟪scalarL2 b, scalarL2 (multiplyTest h f)⟫_ℝ := by
    rw [scalarTriple, scalarTriple]
    congr 1
    funext x
    ring
  have hc : ⟪scalarL2 f, scalarL2 (multiplyTest g c)⟫_ℝ =
      ⟪scalarL2 c, scalarL2 (multiplyTest f g)⟫_ℝ := by
    rw [scalarTriple, scalarTriple]
    congr 1
    funext x
    ring
  rw [hb, hc]
  ring

private theorem triple_euler (a b c : DifferentialSlot) (q : TensorTest) :
    let F := DifferentialSlot.word [a, b, c]
    Integrable (F q) ∧ ∃ A : TensorTest, ∀ h : TensorTest,
      HasDerivAt (fun t : ℝ => ∫ x, F (q + t • h) x) ⟪tensorL2 A, tensorL2 h⟫_ℝ 0 := by
  intro F
  have he (v : TensorTest) (x : Space3) : F v x = a.op v x * b.op v x * c.op v x := by
    simp [F, DifferentialSlot.word, mul_assoc]
  obtain ⟨A, hA⟩ := a.adjoint (multiplyTest (b.op q) (c.op q))
  obtain ⟨B, hB⟩ := b.adjoint (multiplyTest (c.op q) (a.op q))
  obtain ⟨C, hC⟩ := c.adjoint (multiplyTest (a.op q) (b.op q))
  refine ⟨?_, A + B + C, fun h => ?_⟩
  · rw [funext (he q)]
    exact ((multiplyTest (a.op q) (b.op q)).memLp 2 volume).integrable_mul ((c.op q).memLp 2 volume)
  · simp only [map_add, inner_add_left, ← hA, ← hB, ← hC, he, map_smul]
    exact triple_derivative ..

theorem DifferentialPoly.euler {n : ℕ} {F : TensorTest → Function3}
    (hf : DifferentialPoly n F) (hn : n = 3) (q : TensorTest) :
    Integrable (F q) ∧ ∃ A : TensorTest, ∀ h : TensorTest,
      HasDerivAt (fun t : ℝ => ∫ x, F (q + t • h) x) ⟪tensorL2 A, tensorL2 h⟫_ℝ 0 := by
  induction hf generalizing q with
  | word l =>
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hn
    exact triple_euler a b c q
  | zero =>
    refine ⟨integrable_zero _ _ _, 0, fun h => ?_⟩
    simp
    exact hasDerivAt_const _ _
  | @add n F G _ _ ih ik =>
    obtain ⟨hi, A, hA⟩ := ih hn q
    obtain ⟨hj, B, hB⟩ := ik hn q
    refine ⟨hi.fun_add hj, A + B, fun h => ?_⟩
    have he (w : TensorTest) : (∫ x, F w x + G w x) = (∫ x, F w x) + (∫ x, G w x) :=
      integral_add (ih hn w).1 (ik hn w).1
    simp only [he, map_add, inner_add_left]
    exact (hA h).add (hB h)
  | scale r _ ih =>
    obtain ⟨hi, A, hA⟩ := ih hn q
    refine ⟨hi.const_mul r, r • A, fun h => ?_⟩
    simp only [integral_const_mul, map_smul, real_inner_smul_left]
    exact (hA h).const_mul r

end QG.Geometry
