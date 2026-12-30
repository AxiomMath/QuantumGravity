import QG.Scalar.Scattering.Trees.Vertices.TreeScale

/-! Coupling normalization of the action and the recursively defined tree. -/

noncomputable section
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

private theorem vertex_mul_inv_ratio (c c₀ : Constants) :
    c.vertex * (c.vertex / c₀.vertex)⁻¹ = c₀.vertex := by
  field_simp [(vertex_pos c).ne', (vertex_pos c₀).ne']

private theorem curvature_coupling (c c₀ : Constants) (a : ℂ) :
    a / (c.vertex : ℂ) ^ 2 =
      (((c.vertex / c₀.vertex)⁻¹ : ℝ) : ℂ) ^ 2 * (a / (c₀.vertex : ℂ) ^ 2) := by
  have hc : (c.vertex : ℂ) ≠ 0 := by exact_mod_cast (vertex_pos c).ne'
  have hc₀ : (c₀.vertex : ℂ) ≠ 0 := by exact_mod_cast (vertex_pos c₀).ne'
  push_cast
  field_simp [hc, hc₀]

/-- Compensating for the change of vertex leaves the metric unchanged. -/
theorem tensorMetric_coupling (c c₀ : Constants) (v : PlaneField) :
    tensorMetric c ((c.vertex / c₀.vertex)⁻¹ • v) = tensorMetric c₀ v := by
  funext X
  change eta + c.vertex • ((c.vertex / c₀.vertex)⁻¹ • (v X).1) = _
  rw [smul_smul, vertex_mul_inv_ratio]
  rfl

private theorem complexD_coupling_smul (a : ℝ) (f : Four → ℂ) (i : Index) :
    complexD (a • f) i = a • complexD f i := by
  funext X
  simp only [complexD, fderiv_const_smul_field, Pi.smul_apply, smul_apply]

private theorem gradProduct_coupling_smul (a : ℝ) (v : PlaneField) (X : Four) :
    gradProduct (a • v) X = (a : ℂ) ^ 2 • gradProduct v X := by
  have hf : (fun Y => ((a • v) Y).2) = a • (fun Y => (v Y).2) := rfl
  ext i j
  change complexD (fun Y => ((a • v) Y).2) i X * complexD (fun Y => ((a • v) Y).2) j X =
    (a : ℂ) ^ 2 * (complexD (fun Y => (v Y).2) i X * complexD (fun Y => (v Y).2) j X)
  rw [hf, complexD_coupling_smul, complexD_coupling_smul]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

private theorem traceWith_coupling_smul (z : ℂ) (g R : CTensor) :
    traceWith g (z • R) = z * traceWith g R := by
  simp only [traceWith, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem traceAdjusted_coupling_smul (z : ℂ) (g h R : CTensor) :
    z • R - (traceWith h (z • R) / 2) • g = z • (R - (traceWith h R / 2) • g) := by
  rw [traceWith_coupling_smul, smul_sub, smul_smul, mul_div_assoc]

/-- The Euler gradient scales by the inverse vertex ratio on the rescaled field. -/
theorem euler_coupling (c c₀ : Constants) (v : PlaneField) :
    euler c ((c.vertex / c₀.vertex)⁻¹ • v) = (c.vertex / c₀.vertex)⁻¹ • euler c₀ v := by
  let r := (c.vertex / c₀.vertex)⁻¹
  let g := tensorMetric c₀ v
  let h := (g 0)⁻¹
  let R := ric g 0
  let T := gradProduct v 0
  let V := (-(g 0).det) ^ (1 / 2 : ℂ)
  let adj (S : CTensor) := S - (traceWith h S / 2) • g 0
  let J (b : Constants) (S : CTensor) := (-2 / (b.vertex : ℂ) ^ 2) • adj R + (1 / 2 : ℂ) • adj S
  let wave (f : Four → ℂ) := ∑ i, ∑ j, h i j * (complexD (complexD f j) i 0 -
    ∑ a, christoffel g 0 a i j * complexD f a 0)
  let φ (X : Four) := (v X).2
  have hg : tensorMetric c (r • v) = g := tensorMetric_coupling c c₀ v
  have hJ : J c ((r : ℂ) ^ 2 • T) = (r : ℂ) ^ 2 • J c₀ T := by
    have hc : (-2 : ℂ) / (c.vertex : ℂ) ^ 2 = (r : ℂ) ^ 2 * ((-2 : ℂ) / (c₀.vertex : ℂ) ^ 2) :=
      curvature_coupling c c₀ (-2)
    have hT : adj ((r : ℂ) ^ 2 • T) = (r : ℂ) ^ 2 • adj T :=
      traceAdjusted_coupling_smul _ _ _ _
    dsimp only [J]
    rw [hc, hT, ← smul_smul, smul_comm (1 / 2 : ℂ), ← smul_add]
  have hw : wave (r • φ) = r • wave φ := by
    simp only [wave, Complex.real_smul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [complexD_coupling_smul, Pi.smul_apply, Complex.real_smul]
    have hsum : (∑ a, christoffel g 0 a i j * ((r : ℂ) * complexD φ a 0)) =
        (r : ℂ) * ∑ a, christoffel g 0 a i j * complexD φ a 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
    rw [hsum, ← mul_sub, mul_left_comm]
  change euler c (r • v) = r • euler c₀ v
  simp only [euler, hg]
  change V • (c.vertex • (h * J c (gradProduct (r • v) 0) * h), wave (r • φ)) =
    r • (V • (c₀.vertex • (h * J c₀ T * h), wave φ))
  rw [gradProduct_coupling_smul, hJ, smul_comm r V]
  apply congrArg (fun w : Mode => V • w)
  refine Prod.ext ?_ hw
  change c.vertex • (h * ((r : ℂ) ^ 2 • J c₀ T) * h) = r • (c₀.vertex • (h * J c₀ T * h))
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Complex.ofReal_pow, Complex.coe_smul,
    smul_smul, smul_smul]
  have hr : c.vertex * r ^ 2 = r * c₀.vertex := calc
    _ = r * (c.vertex * r) := by ring
    _ = _ := congrArg (r * ·) (vertex_mul_inv_ratio c c₀)
  rw [hr]

/-- The Lagrangian scales by two inverse powers of the vertex ratio. -/
theorem lagrangian_coupling (c c₀ : Constants) (v : PlaneField) :
    lagrangian c ((c.vertex / c₀.vertex)⁻¹ • v) =
      ((c.vertex / c₀.vertex)⁻¹ ^ 2 : ℝ) • lagrangian c₀ v := by
  simp only [lagrangian, tensorMetric_coupling, gradProduct_coupling_smul]
  rw [curvature_coupling c c₀ 2, ← smul_smul, smul_comm (1 / 2 : ℂ), ← smul_sub,
    traceWith_coupling_smul, Complex.real_smul, Complex.ofReal_pow]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem insertWave_coupling_smul (a : ℝ) (k : ι → Four) (A : Finset ι)
    (v : Mode) (t : ι → ℝ) (X : Four) :
    insertWave k A (a • v) t X = a • insertWave k A v t X := by
  unfold insertWave
  rw [smul_comm (cis _) a, smul_comm (∏ i ∈ A, t i) a]

private theorem partialTree_coupling_scaled (c c₀ : Constants) (k : ι → Four) (u : ι → Mode) (j : ℕ) :
    partialTree c k ((c.vertex / c₀.vertex)⁻¹ • u) j =
      (c.vertex / c₀.vertex)⁻¹ • partialTree c₀ k u j := by
  let r := (c.vertex / c₀.vertex)⁻¹
  change partialTree c k (r • u) j = r • partialTree c₀ k u j
  induction j with
  | zero =>
    funext t X
    simp only [partialTree, Pi.smul_apply, insertWave_coupling_smul, Finset.smul_sum]
  | succ j ih =>
    have he : euler c ∘ partialTree c k (r • u) j = r • (euler c₀ ∘ partialTree c₀ k u j) := by
      funext t
      change euler c (partialTree c k (r • u) j t) = r • euler c₀ (partialTree c₀ k u j t)
      rw [ih, Pi.smul_apply, euler_coupling]
    funext t X
    simp only [partialTree, he, coefficient_real_smul, deDonder_real_smul,
      insertWave_coupling_smul, Pi.smul_apply, Finset.smul_sum, smul_add]
    simp only [ih, Pi.smul_apply]

/-- A vertex change rescales the classical field and its coefficient variables. -/
theorem partialTree_coupling (c c₀ : Constants) (k : ι → Four) (u : ι → Mode)
    (j : ℕ) (t : ι → ℝ) :
    partialTree c k u j t =
      (c.vertex / c₀.vertex)⁻¹ • partialTree c₀ k u j ((c.vertex / c₀.vertex) • t) := by
  let a := c.vertex / c₀.vertex
  have ha : a ≠ 0 := div_ne_zero (vertex_pos c).ne' (vertex_pos c₀).ne'
  have h := congrFun (partialTree_coupling_scaled c c₀ k (a • u) j) t
  change partialTree c k (a⁻¹ • (a • u)) j t = a⁻¹ • partialTree c₀ k (a • u) j t at h
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h
  exact h.trans (congrArg (a⁻¹ • ·) (partialTree_diagonal c₀ k u (fun _ => a) (fun _ => ha) j t))

/-- At arity at least two, the tree carries one vertex power per leg minus two. -/
theorem tree_coupling (c c₀ : Constants) (k : ι → Four) (u : ι → Mode)
    (hcard : 2 ≤ Fintype.card ι) :
    tree c k u = ((c.vertex / c₀.vertex) ^ (Fintype.card ι - 2) : ℝ) • tree c₀ k u := by
  let a := c.vertex / c₀.vertex
  let n := Fintype.card ι - 3
  have ha : a ≠ 0 := div_ne_zero (vertex_pos c).ne' (vertex_pos c₀).ne'
  let f := lagrangian c₀ ∘ partialTree c₀ k u n
  have hl : lagrangian c ∘ partialTree c k u n =
      (a⁻¹ ^ 2 : ℝ) • (fun t : ι → ℝ => f (fun i => a * t i)) := by
    funext t
    change lagrangian c (partialTree c k u n t) =
      (a⁻¹ ^ 2 : ℝ) • lagrangian c₀ (partialTree c₀ k u n (a • t))
    rw [partialTree_coupling, lagrangian_coupling]
  change coefficient Finset.univ (lagrangian c ∘ partialTree c k u n) =
    a ^ (Fintype.card ι - 2) • coefficient Finset.univ f
  rw [hl, coefficient_real_smul, coefficient_diagonal Finset.univ f (fun _ => a) (fun _ => ha),
    Finset.prod_const, Finset.card_univ, smul_smul]
  have hn : 2 + (Fintype.card ι - 2) = Fintype.card ι := by omega
  have hp : a⁻¹ ^ 2 * a ^ Fintype.card ι = a ^ (Fintype.card ι - 2) := by
    calc
      _ = a⁻¹ ^ 2 * (a ^ 2 * a ^ (Fintype.card ι - 2)) := by rw [← pow_add, hn]
      _ = _ := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
  rw [hp]

/-- Constants with unit vertex for normalized scattering computations. -/
def unitVertexConstants : Constants where
  G := 1
  hbar := 32 * Real.pi
  gravity := by norm_num
  quantum := mul_pos (by norm_num) Real.pi_pos

@[simp] theorem unitVertexConstants_vertex : unitVertexConstants.vertex = 1 := by
  have h : (32 * Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  simp [Constants.vertex, unitVertexConstants, h]

theorem tree_unit_vertex (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hcard : 2 ≤ Fintype.card ι) :
    tree c k u = (c.vertex ^ (Fintype.card ι - 2) : ℝ) • tree unitVertexConstants k u := by
  simpa only [unitVertexConstants_vertex, div_one] using tree_coupling c unitVertexConstants k u hcard


end QG.Scalar.Scattering
