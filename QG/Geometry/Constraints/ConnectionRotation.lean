import QG.Geometry.Constraints.RotationAlgebra
import QG.Geometry.Hamiltonian.CurvatureBulk

/-! Connection and Ricci covariance for the affine spatial similarities. -/

noncomputable section
open Matrix
namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

theorem matrix_entries (A : Mat3) (i j : Axis) :
    T.mat A i j = ∑ a, ∑ b, (T.R i a * T.R j b) * A a b := by
  rw [mat, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem connection_entries (G : Axis → Axis → Axis → ℝ) (i j k : Axis) :
    T.conn G i j k = ∑ a, ∑ b, ∑ d, (T.R i a * T.R j b * T.R k d) * G a b d := by
  simp only [conn, matrix_entries, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => by ring

private theorem weighted_pull_derivative {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (f : ι → Function3) {x : Space3}
    (hf : ∀ a, DifferentiableAt ℝ (f a) (T.point x)) (i : Axis) :
    partialD (fun y => ∑ a, w a * f a (T.point y)) i x =
      T.length⁻¹ * ∑ b, T.R i b * ∑ a, w a * partialD (f a) b (T.point x) := by
  have hp : DifferentiableAt ℝ T.point x := (T.linear.differentiable.add_const _).differentiableAt
  rw [partialD_sum _ (f := fun a y => w a * f a (T.point y))
    (fun a _ => (hf a |>.comp x hp).const_mul _)]
  have he (a : ι) : partialD (fun y => f a (T.point y)) i x =
      T.length⁻¹ * T.vec (fun b => partialD (f a) b (T.point x)) i :=
    T.partial_pull (hf a) i
  simp only [partialD_scale, he, vec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

theorem entry_metric {h : Metric3} (hh : MatSmooth 1 h) (x : Space3) (i j k : Axis) :
    entryD (T.metric h) i j k x =
      T.length⁻¹ * T.conn (fun a b d => entryD h a b d (T.point x)) i j k := by
  have he : (fun y => T.metric h y j k) =
      fun y => ∑ a : Axis × Axis, (T.R j a.1 * T.R k a.2) * h (T.point y) a.1 a.2 := by
    funext y
    simp only [metric, matrix_entries, Fintype.sum_prod_type]
  simp only [entryD]
  rw [he, T.weighted_pull_derivative (fun a : Axis × Axis => T.R j a.1 * T.R k a.2)
    (fun a y => h y a.1 a.2) (fun a => hh.differentiable le_rfl a.1 a.2 _) i]
  simp only [conn, matrix_entries, Matrix.of_apply, Fintype.sum_prod_type]

private theorem connection_swap12 (G : Axis → Axis → Axis → ℝ) (i j k : Axis) :
    T.conn G j i k = T.conn (fun a b d => G b a d) i j k := by
  simp only [connection_entries]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => by ring

private theorem connection_swap23 (G : Axis → Axis → Axis → ℝ) (i j k : Axis) :
    T.conn G i k j = T.conn (fun a b d => G a d b) i j k := by
  simp only [connection_entries]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

private theorem flat_connection_metric {h : Metric3} (hh : MatSmooth 1 h)
    (x : Space3) (i j k : Axis) :
    flatGamma (T.metric h) i j k x =
      T.length⁻¹ * T.conn (fun a b d => flatGamma h a b d (T.point x)) i j k := by
  let D : Axis → Axis → Axis → ℝ := fun a b d => entryD h a b d (T.point x)
  change (entryD (T.metric h) j i k x + entryD (T.metric h) k i j x -
    entryD (T.metric h) i j k x) / 2 = _
  simp only [T.entry_metric hh]
  change (T.length⁻¹ * T.conn D j i k + T.length⁻¹ * T.conn D k i j -
    T.length⁻¹ * T.conn D i j k) / 2 = _
  rw [T.connection_swap12 D i j k, T.connection_swap12 D i k j,
    T.connection_swap23 (fun a b d => D b a d) i j k]
  simp only [flatGamma, ← mul_add, ← mul_sub, mul_div_assoc]
  congr 1
  simp only [connection_entries, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_div, ← mul_add, ← mul_sub, ← mul_div_assoc, D]

private theorem orthogonal_columns (a b : Axis) :
    (∑ i, T.R i a * T.R i b) = if a = b then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    using congrArg (fun A : Mat3 => A a b) T.ortho

private theorem contract_columns (D : Axis → Axis → ℝ) :
    (∑ i, ∑ a, ∑ b, (T.R i a * T.R i b) * D a b) = ∑ a, D a a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, T.orthogonal_columns, ite_mul, one_mul, zero_mul]
  simp

private theorem raise_connection (A : Mat3) (G : Axis → Axis → Axis → ℝ) (i j k : Axis) :
    (∑ b, T.mat A i b * T.conn G b j k) =
      T.conn (fun a p q => ∑ b, A a b * G b p q) i j k := by
  let M : Axis → ℝ := fun a => T.mat (Matrix.of (G a)) j k
  have hl : (∑ b, T.mat A i b * T.conn G b j k) = (T.mat A *ᵥ (T.R *ᵥ M)) i := by
    simp only [Matrix.mulVec, dotProduct, M, conn]
  rw [hl, Matrix.mulVec_mulVec, mat, Matrix.mul_assoc (T.R * A), T.ortho, mul_one,
    ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, M, conn, matrix_entries, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring

theorem gamma_metric {h : Metric3} (hh : MatSmooth 1 h) (x : Space3) (i j k : Axis) :
    gamma3 (T.metric h) x i j k =
      T.length⁻¹ * T.conn (gamma3 h (T.point x)) i j k := by
  simp only [gamma_formula, T.flat_connection_metric hh, metric, T.mat_inv]
  simp_rw [mul_left_comm _ T.length⁻¹]
  rw [← Finset.mul_sum, T.raise_connection]
  congr 2
  funext a b d
  exact (gamma_formula h a b d (T.point x)).symm

private theorem derivative_connection (G : Space3 → Axis → Axis → Axis → ℝ)
    {x : Space3} (hG : ∀ a b d, DifferentiableAt ℝ (fun y => G y a b d) (T.point x))
    (i j k l : Axis) :
    partialD (fun y => T.length⁻¹ * T.conn (G (T.point y)) i j k) l x =
      T.length⁻¹ ^ 2 * ∑ e, T.R l e *
        T.conn (fun a b d => partialD (fun y => G y a b d) e (T.point x)) i j k := by
  have he : (fun y => T.conn (G (T.point y)) i j k) =
      fun y => ∑ a : Axis × Axis × Axis,
        (T.R i a.1 * T.R j a.2.1 * T.R k a.2.2) * G (T.point y) a.1 a.2.1 a.2.2 := by
    funext y
    simp only [connection_entries, Fintype.sum_prod_type]
  rw [partialD_scale, he]
  dsimp only
  rw [T.weighted_pull_derivative
    (fun a : Axis × Axis × Axis => T.R i a.1 * T.R j a.2.1 * T.R k a.2.2)
    (fun a y => G y a.1 a.2.1 a.2.2) (fun a => hG a.1 a.2.1 a.2.2) l]
  simp only [connection_entries, Fintype.sum_prod_type, pow_two, mul_assoc]

private theorem matrix_sum_entries (D : Axis → Axis → Axis → ℝ) (i j : Axis) :
    (∑ a, T.mat (Matrix.of (D a)) i j) =
      T.mat (Matrix.of fun b d => ∑ a, D a b d) i j := by
  simp only [matrix_entries, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

private theorem contract_derivative_first (D : Axis → Axis → Axis → Axis → ℝ)
    (i j : Axis) :
    (∑ k, ∑ a, T.R k a * T.conn (D a) k i j) =
      T.mat (Matrix.of fun b d => ∑ a, D a a b d) i j := by
  calc
    _ = ∑ k, ∑ a, ∑ b, (T.R k a * T.R k b) * T.mat (Matrix.of (D a b)) i j := by
      simp only [conn, Finset.mul_sum, mul_assoc]
    _ = ∑ a, T.mat (Matrix.of (D a a)) i j := T.contract_columns _
    _ = _ := T.matrix_sum_entries _ i j

private theorem connection_middle (G : Axis → Axis → Axis → ℝ) (a i b : Axis) :
    T.conn G a i b =
      ∑ j, T.R i j * T.mat (Matrix.of fun u v => G u j v) a b := by
  simp only [connection_entries, matrix_entries, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => by ring

theorem trace_connection_middle (G : Axis → Axis → Axis → ℝ) (i : Axis) :
    (∑ k, T.conn G k i k) = ∑ a, T.R i a * ∑ k, G k a k := by
  simp only [connection_middle]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => congrArg (T.R i a * ·) ?_
  exact T.mat_trace (Matrix.of fun u v => G u a v)

private theorem trace_connection_last (G : Axis → Axis → Axis → ℝ) (i : Axis) :
    (∑ k, T.conn G k k i) = ∑ a, T.R i a * ∑ k, G k k a := by
  simp only [T.connection_swap23 G _ i, trace_connection_middle]

private theorem contract_derivative_second (D : Axis → Axis → Axis → Axis → ℝ)
    (i j : Axis) :
    (∑ k, ∑ a, T.R j a * T.conn (D a) k i k) =
      T.mat (Matrix.of fun b d => ∑ a, D d a b a) i j := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, trace_connection_middle, matrix_entries, Matrix.of_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun a _ => by ring

private theorem contract_product_first (G : Axis → Axis → Axis → ℝ) (i j : Axis) :
    (∑ k, ∑ l, T.conn G k k l * T.conn G l i j) =
      T.mat (Matrix.of fun b d => ∑ k, ∑ l, G k k l * G l b d) i j := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, trace_connection_last]
  calc
    _ = ∑ l, ∑ a, ∑ b, (T.R l a * T.R l b) *
        ((∑ k, G k k a) * T.mat (Matrix.of (G b)) i j) := by
      simp only [conn]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a, (∑ k, G k k a) * T.mat (Matrix.of (G a)) i j := T.contract_columns _
    _ = T.mat (Matrix.of fun b d => ∑ a, (∑ k, G k k a) * G a b d) i j := by
      rw [← T.matrix_sum_entries]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [matrix_entries, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by
      apply congrArg (fun A : Mat3 => T.mat A i j)
      ext b d
      simp only [Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_comm

private theorem trace_product_entries (A B : Mat3) :
    (∑ k, ∑ l, T.mat A k l * T.mat B l k) = ∑ k, ∑ l, A k l * B l k := by
  have h : (T.mat A * T.mat B).trace = (A * B).trace := by
    rw [← T.mat_mul, T.mat_trace]
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply] using h

private theorem contract_product_second (G : Axis → Axis → Axis → ℝ) (i j : Axis) :
    (∑ k, ∑ l, T.conn G k j l * T.conn G l i k) =
      T.mat (Matrix.of fun b d => ∑ k, ∑ l, G k d l * G l b k) i j := by
  let A (a : Axis) : Mat3 := Matrix.of fun u v => G u a v
  have he (k l : Axis) :
      T.conn G k j l * T.conn G l i k =
        ∑ b, ∑ d, (T.R i b * T.R j d) * (T.mat (A d) k l * T.mat (A b) l k) := by
    rw [T.connection_middle G k j l, T.connection_middle G l i k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by dsimp only [A]; ring
  have hs (F : Axis → Axis → Axis → Axis → ℝ) :
      (∑ k, ∑ l, ∑ b, ∑ d, F k l b d) = ∑ b, ∑ d, ∑ k, ∑ l, F k l b d := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p q : Axis × Axis) => F p.1 p.2 q.1 q.2))
  simp only [he, hs, ← Finset.mul_sum]
  conv_rhs => rw [T.matrix_entries]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  rw [T.trace_product_entries]
  rfl

private theorem transform_ricci_entry
    (G : Axis → Axis → Axis → ℝ) (D : Axis → Axis → Axis → Axis → ℝ) (i j : Axis) :
    (∑ k, ((∑ a, T.R k a * T.conn (D a) k i j) -
      (∑ a, T.R j a * T.conn (D a) k i k) +
      ∑ l, (T.conn G k k l * T.conn G l i j - T.conn G k j l * T.conn G l i k))) =
    T.mat (Matrix.of fun b d => ∑ k, (D k k b d - D d k b k +
      ∑ l, (G k k l * G l b d - G k d l * G l b k))) i j := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    T.contract_derivative_first, T.contract_derivative_second,
    T.contract_product_first, T.contract_product_second, matrix_entries, Matrix.of_apply,
    mul_add, mul_sub]

theorem ricci_metric {h : Metric3} (hh : MatSmooth 2 h) (hd : ∀ x, 0 < (h x).det) (x : Space3) :
    Matrix.of (ricci3 (T.metric h) x) =
      T.length⁻¹ ^ 2 • T.mat (Matrix.of (ricci3 h (T.point x))) := by
  let G := gamma3 h
  have hg (i j k : Axis) : DifferentiableAt ℝ (fun y => G y i j k) (T.point x) :=
    (christ_smooth hh hd j).differentiable le_rfl i k _
  have hγ (i j k : Axis) : (fun y => gamma3 (T.metric h) y i j k) =
      fun y => T.length⁻¹ * T.conn (G (T.point y)) i j k :=
    funext fun y => T.gamma_metric (hh.of_le (by decide)) y i j k
  have hmul (a b : ℝ) : (T.length⁻¹ * a) * (T.length⁻¹ * b) =
      T.length⁻¹ ^ 2 * (a * b) := by ring
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  unfold ricci3
  simp only [hγ, T.derivative_connection G hg]
  simp only [T.gamma_metric (hh.of_le (by decide)), hmul, ← mul_sub,
    ← Finset.mul_sum, ← mul_add]
  exact congrArg (T.length⁻¹ ^ 2 * ·) (T.transform_ricci_entry (G (T.point x))
    (fun a b d e => partialD (fun y => G y b d e) a (T.point x)) i j)

end QG.Geometry.SpatialSimilarity
