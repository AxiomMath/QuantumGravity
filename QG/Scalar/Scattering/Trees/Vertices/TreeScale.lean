import QG.Scalar.Scattering.SoftLimits.Packets.Hard
import QG.Scalar.Scattering.Trees.Vertices.Homogeneous

/-! Dilation in spacetime and the resulting degree of the tree amplitude. -/

noncomputable section
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

private theorem complexD_dilate (a : ℝ) (f : Four → ℂ) (i : Index) :
    complexD (fun X => f (a • X)) i = fun X => (a : ℂ) * complexD f i (a • X) := by
  funext X
  rw [complexD, fderiv_comp_smul]
  rfl

private theorem complexD_weighted_dilate (a : ℝ) (f : Four → ℂ) (i : Index) (X : Four) :
    complexD (fun Y => (a : ℂ) * f (a • Y)) i X =
      (a : ℂ) ^ 2 * complexD f i (a • X) := by
  change fderiv ℝ (a • (fun Y => f (a • Y))) X (unit4 i) =
    (a : ℂ) ^ 2 * fderiv ℝ f (a • X) (unit4 i)
  simp only [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_apply,
    Complex.real_smul, pow_two, mul_assoc]

private theorem christoffel_dilate (a : ℝ) (g : Four → CTensor) (X : Four) (b i j : Index) :
    christoffel (fun Y => g (a • Y)) X b i j = (a : ℂ) * christoffel g (a • X) b i j := by
  have hD (d k l : Index) :
      complexD (fun Y => g (a • Y) d k) l X = (a : ℂ) * complexD (fun Y => g Y d k) l (a • X) :=
    congrFun (complexD_dilate a (fun Y => g Y d k) l) X
  simp only [christoffel, hD]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

private theorem ric_dilate (a : ℝ) (g : Four → CTensor) (X : Four) :
    ric (fun Y => g (a • Y)) X = (a : ℂ) ^ 2 • ric g (a • X) := by
  have hD (b i j l : Index) :
      complexD (fun Y => (a : ℂ) * christoffel g (a • Y) b i j) l X =
        (a : ℂ) ^ 2 * complexD (fun Y => christoffel g Y b i j) l (a • X) :=
    complexD_weighted_dilate a (fun Y => christoffel g Y b i j) l X
  ext i j
  simp only [ric, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, christoffel_dilate, hD,
    mul_add, mul_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

private theorem tensorMetric_dilate (c : Constants) (a : ℝ) (v : PlaneField) :
    tensorMetric c (fun X => v (a • X)) = fun X => tensorMetric c v (a • X) := rfl

private theorem gradProduct_dilate (a : ℝ) (v : PlaneField) (X : Four) :
    gradProduct (fun Y => v (a • Y)) X = (a : ℂ) ^ 2 • gradProduct v (a • X) := by
  ext i j
  simp only [gradProduct, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    complexD_dilate a (fun Y => (v Y).2)]
  ring

private theorem traceWith_complex_smul (z : ℂ) (g R : CTensor) :
    traceWith g (z • R) = z * traceWith g R := by
  simp only [traceWith, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem traceAdjusted_smul (z : ℂ) (g h R : CTensor) :
    z • R - (traceWith h (z • R) / 2) • g = z • (R - (traceWith h R / 2) • g) := by
  rw [traceWith_complex_smul, smul_sub, smul_smul, mul_div_assoc]

/-- A dilation contributes two powers of its spacetime scale to the Euler gradient. -/
theorem euler_dilate (c : Constants) (a : ℝ) (v : PlaneField) :
    euler c (fun X => v (a • X)) = (a ^ 2 : ℝ) • euler c v := by
  let g := tensorMetric c v
  let φ := fun Y => (v Y).2
  let z : ℂ := (a : ℂ) ^ 2
  have hD (i j : Index) :
      complexD (fun X => (a : ℂ) * complexD φ j (a • X)) i 0 =
        z * complexD (complexD φ j) i 0 := by
    simpa only [smul_zero] using complexD_weighted_dilate a (complexD φ j) i 0
  have hs :
      (∑ i, ∑ j, (g 0)⁻¹ i j * (z * complexD (complexD φ j) i 0 -
        ∑ b, ((a : ℂ) * christoffel g 0 b i j) * ((a : ℂ) * complexD φ b 0))) =
      z * ∑ i, ∑ j, (g 0)⁻¹ i j * (complexD (complexD φ j) i 0 -
        ∑ b, christoffel g 0 b i j * complexD φ b 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm z, mul_sub z, Finset.mul_sum]
    apply congrArg (fun T : ℂ => (g 0)⁻¹ i j * (z * complexD (complexD φ j) i 0 - T))
    exact Finset.sum_congr rfl fun b _ => by dsimp [z]; ring
  simp only [φ, z] at hD
  simp only [g, φ, z] at hs
  rw [← Complex.coe_smul, Complex.ofReal_pow]
  simp only [euler, tensorMetric_dilate, ric_dilate, gradProduct_dilate,
    christoffel_dilate, complexD_dilate a (fun Y => (v Y).2), hD, smul_zero, traceAdjusted_smul, hs]
  rw [smul_comm ((a : ℂ) ^ 2), smul_comm (-2 / (c.vertex : ℂ) ^ 2),
    smul_comm (1 / 2 : ℂ), ← smul_add, Matrix.mul_smul, Matrix.smul_mul,
    smul_comm c.vertex]
  simp only [Prod.smul_mk, smul_eq_mul]

/-- A dilation contributes two powers of its spacetime scale to the Lagrangian. -/
theorem lagrangian_dilate (c : Constants) (a : ℝ) (v : PlaneField) :
    lagrangian c (fun X => v (a • X)) = (a ^ 2 : ℝ) • lagrangian c v := by
  simp only [lagrangian, tensorMetric_dilate, ric_dilate, gradProduct_dilate, smul_zero]
  rw [smul_comm (2 / (c.vertex : ℂ) ^ 2), smul_comm (1 / 2 : ℂ), ← smul_sub,
    traceWith_complex_smul, Complex.real_smul, Complex.ofReal_pow]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coefficient_real_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Finset ι) (a : ℝ) (f : (ι → ℝ) → V) :
    coefficient A (a • f) = a • coefficient A f := by
  let diff (i : ι) (g : (ι → ℝ) → V) (t : ι → ℝ) := fderiv ℝ g t (Pi.single i 1)
  have hstep (i : ι) (g : (ι → ℝ) → V) : diff i (a • g) = a • diff i g := by
    funext t
    simp only [diff, fderiv_const_smul_field, Pi.smul_apply, smul_apply]
  have hfold (l : List ι) : l.foldr diff (a • f) = a • l.foldr diff f := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons, ih, hstep]
  exact congrFun (hfold A.toList) 0

private theorem deDonder_dilate (a : ℝ) (ha : a ≠ 0) (p : ℝ) (v : Mode) :
    deDonder (a ^ 2 * p) ((a ^ 2 : ℝ) • v) = deDonder p v := by
  rw [deDonder_real_smul]
  unfold deDonder
  rw [smul_smul, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 ha), mul_one]

private theorem minkowski_dilate (a : ℝ) (p X : Four) :
    minkowski (a • p) X = minkowski p (a • X) := by
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
    real_inner_smul_right]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem insertWave_dilate (a : ℝ) (k : ι → Four) (A : Finset ι) (v : Mode)
    (t : ι → ℝ) (X : Four) :
    insertWave (a • k) A v t X = insertWave k A v t (a • X) := by
  simp only [insertWave, Pi.smul_apply, ← Finset.smul_sum, minkowski_dilate]

/-- Scaling the momenta dilates the spacetime argument at every step. -/
theorem partialTree_dilate (c : Constants) (a : ℝ) (ha : a ≠ 0) (k : ι → Four)
    (u : ι → Mode) (n : ℕ) :
    partialTree c (a • k) u n = fun t X => partialTree c k u n t (a • X) := by
  induction n with
  | zero =>
    funext t X
    simp only [partialTree, insertWave_dilate]
  | succ n ih =>
    have he : euler c ∘ partialTree c (a • k) u n =
        (a ^ 2 : ℝ) • (euler c ∘ partialTree c k u n) := by
      funext t
      change euler c (partialTree c (a • k) u n t) =
        (a ^ 2 : ℝ) • euler c (partialTree c k u n t)
      rw [ih, euler_dilate]
    funext t X
    simp only [partialTree]
    rw [he, ih]
    simp only [coefficient_real_smul, squareMass_smul, deDonder_dilate a ha, insertWave_dilate]

/-- The tree amplitude is homogeneous of degree two in the momenta. -/
theorem tree_dilate_nonzero (c : Constants) (a : ℝ) (ha : a ≠ 0) (k : ι → Four) (u : ι → Mode) :
    tree c (a • k) u = (a ^ 2 : ℝ) • tree c k u := by
  let n := Fintype.card ι - 3
  have hl : lagrangian c ∘ partialTree c (a • k) u n =
      (a ^ 2 : ℝ) • (lagrangian c ∘ partialTree c k u n) := by
    funext t
    change lagrangian c (partialTree c (a • k) u n t) =
      (a ^ 2 : ℝ) • lagrangian c (partialTree c k u n t)
    rw [partialTree_dilate c a ha, lagrangian_dilate]
  exact (congrArg (coefficient Finset.univ) hl).trans (coefficient_real_smul _ _ _)

theorem tree_dilate (c : Constants) (a : ℝ) (ha : 0 < a) (k : ι → Four) (u : ι → Mode) :
    tree c (a • k) u = (a ^ 2 : ℝ) • tree c k u :=
  tree_dilate_nonzero c a ha.ne' k u

private theorem project_dilate (a : ℝ) (ha : 0 < a) (k : Space3) :
    Project (a • k) = Project k := by
  ext i j
  simp only [Project, Matrix.of_apply, PiLp.smul_apply, norm_smul, Real.norm_of_nonneg ha.le,
    smul_eq_mul, mul_pow]
  rw [show a * k i * (a * k j) = a ^ 2 * (k i * k j) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]

/-- The spin basis is unchanged along positive momentum rays. -/
theorem basisMode_dilate (a : ℝ) (ha : 0 < a) (k : Space3) (t : Component) :
    basisMode (a • k) t = basisMode k t := by
  rcases t with ⟨i, j⟩ | t
  · simp only [basisMode, TTproject, project_dilate a ha]
  · rfl

/-- Dilating both shells scales every tree spin entry by the square of the dilation. -/
theorem treeEntry_dilate (c : Constants) (a : ℝ) (ha : 0 < a)
    {r s : ℕ} (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) :
    treeEntry c (a • p) (a • q) i j = (a ^ 2 : ℝ) • treeEntry c p q i j := by
  simp only [treeEntry, signedLegs_smul a ha.le, Pi.smul_apply, basisMode_dilate a ha,
    tree_dilate c a ha]

end QG.Scalar.Scattering
