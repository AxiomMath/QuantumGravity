import QG.Boson.Symbol.PlaneJet

/-! Orthogonal transport of the complex metric and connection jets of the cubic. The finite
contractions follow Geometry.ConnectionRotation with complex entries and no length change.
-/

noncomputable section
open Matrix
namespace QG.Scalar.Scattering
open ScalarModel Boson

/-- The complex extension of a spatial rotation acts by transpose on
metric indices, including the two derivative indices. -/
structure CubicRotation where
  R : MetricMatrix
  ortho : Rᵀ * R = 1

namespace CubicRotation

open private connectionNumerator connectionJet connectionDerivativeJet
  from QG.Boson.Symbol.Curvature
open private cubicJet_line_derivative from QG.Boson.Symbol.CubicJet

variable (T : CubicRotation)

private theorem ortho' : T.R * T.Rᵀ = 1 := mul_eq_one_comm.mp T.ortho

def mat (A : MetricMatrix) : MetricMatrix := T.R * A * T.Rᵀ

private def conn (Γ : Axis → Axis → Axis → ℂ) (i j k : Axis) : ℂ :=
  ∑ a, T.R i a * T.mat (Matrix.of (Γ a)) j k

theorem mat_add (A B : MetricMatrix) : T.mat (A + B) = T.mat A + T.mat B := by
  simp only [mat, Matrix.mul_add, Matrix.add_mul]

theorem mat_smul (r : ℂ) (A : MetricMatrix) : T.mat (r • A) = r • T.mat A := by
  simp only [mat, Matrix.mul_smul, Matrix.smul_mul]

private theorem mat_mul (A B : MetricMatrix) : T.mat (A * B) = T.mat A * T.mat B := by
  simp only [mat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T.Rᵀ T.R, T.ortho, Matrix.one_mul]

private theorem mat_one : T.mat 1 = 1 := by
  rw [mat, Matrix.mul_one, T.ortho']

private theorem mat_transpose (A : MetricMatrix) : (T.mat A)ᵀ = T.mat Aᵀ := by
  simp only [mat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem mat_det (A : MetricMatrix) : (T.mat A).det = A.det := by
  have hdet : T.R.det * T.Rᵀ.det = 1 := by
    rw [← Matrix.det_mul, T.ortho', Matrix.det_one]
  rw [mat, Matrix.det_mul, Matrix.det_mul]
  calc
    (T.R.det * A.det) * T.Rᵀ.det = A.det * (T.R.det * T.Rᵀ.det) := by ac_rfl
    _ = A.det := by rw [hdet, mul_one]

private theorem mat_inv (A : MetricMatrix) : (T.mat A)⁻¹ = T.mat A⁻¹ := by
  have hR : T.R⁻¹ = T.Rᵀ := Matrix.inv_eq_right_inv T.ortho'
  have hRt : (T.Rᵀ)⁻¹ = T.R := Matrix.inv_eq_right_inv T.ortho
  simp only [mat, Matrix.mul_inv_rev, hR, hRt, Matrix.mul_assoc]

private theorem mat_trace (A : MetricMatrix) : (T.mat A).trace = A.trace := by
  rw [mat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, T.ortho, Matrix.one_mul]

private theorem mat_neg (A : MetricMatrix) : T.mat (-A) = -T.mat A := by
  simp only [mat, Matrix.mul_neg, Matrix.neg_mul]

theorem mat_dot (A B : MetricMatrix) :
    (∑ i, ∑ j, T.mat A i j * T.mat B i j) = ∑ i, ∑ j, A i j * B i j := by
  have h : (T.mat A * (T.mat B)ᵀ).trace = (A * Bᵀ).trace := by
    rw [T.mat_transpose, ← T.mat_mul, T.mat_trace]
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] using h

theorem matrix_entries (A : MetricMatrix) (i j : Axis) :
    T.mat A i j = ∑ a, ∑ b, (T.R i a * T.R j b) * A a b := by
  rw [mat, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem connection_entries (G : Axis → Axis → Axis → ℂ) (i j k : Axis) :
    T.conn G i j k = ∑ a, ∑ b, ∑ d, (T.R i a * T.R j b * T.R k d) * G a b d := by
  simp only [conn, matrix_entries, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => by ring

private theorem connection_swap12 (G : Axis → Axis → Axis → ℂ) (i j k : Axis) :
    T.conn G j i k = T.conn (fun a b d => G b a d) i j k := by
  simp only [connection_entries]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => by ring

private theorem connection_swap23 (G : Axis → Axis → Axis → ℂ) (i j k : Axis) :
    T.conn G i k j = T.conn (fun a b d => G a d b) i j k := by
  simp only [connection_entries]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

private theorem orthogonal_columns (a b : Axis) :
    (∑ i, T.R i a * T.R i b) = if a = b then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    using congrArg (fun A : MetricMatrix => A a b) T.ortho

private theorem contract_columns (D : Axis → Axis → ℂ) :
    (∑ i, ∑ a, ∑ b, (T.R i a * T.R i b) * D a b) = ∑ a, D a a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, T.orthogonal_columns, ite_mul, one_mul, zero_mul]
  simp

private theorem raise_connection (A : MetricMatrix) (G : Axis → Axis → Axis → ℂ) (i j k : Axis) :
    (∑ b, T.mat A i b * T.conn G b j k) =
      T.conn (fun a p q => ∑ b, A a b * G b p q) i j k := by
  let M : Axis → ℂ := fun a => T.mat (Matrix.of (G a)) j k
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

private theorem matrix_sum_entries (D : Axis → Axis → Axis → ℂ) (i j : Axis) :
    (∑ a, T.mat (Matrix.of (D a)) i j) =
      T.mat (Matrix.of fun b d => ∑ a, D a b d) i j := by
  simp only [matrix_entries, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

private theorem contract_derivative_first (D : Axis → Axis → Axis → Axis → ℂ)
    (i j : Axis) :
    (∑ k, ∑ a, T.R k a * T.conn (D a) k i j) =
      T.mat (Matrix.of fun b d => ∑ a, D a a b d) i j := by
  calc
    _ = ∑ k, ∑ a, ∑ b, (T.R k a * T.R k b) * T.mat (Matrix.of (D a b)) i j := by
      simp only [conn, Finset.mul_sum, mul_assoc]
    _ = ∑ a, T.mat (Matrix.of (D a a)) i j := T.contract_columns _
    _ = _ := T.matrix_sum_entries _ i j

private theorem connection_middle (G : Axis → Axis → Axis → ℂ) (a i b : Axis) :
    T.conn G a i b =
      ∑ j, T.R i j * T.mat (Matrix.of fun u v => G u j v) a b := by
  simp only [connection_entries, matrix_entries, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => by ring

private theorem trace_connection_middle (G : Axis → Axis → Axis → ℂ) (i : Axis) :
    (∑ k, T.conn G k i k) = ∑ a, T.R i a * ∑ k, G k a k := by
  simp only [connection_middle]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => congrArg (T.R i a * ·) ?_
  exact T.mat_trace (Matrix.of fun u v => G u a v)

private theorem trace_connection_last (G : Axis → Axis → Axis → ℂ) (i : Axis) :
    (∑ k, T.conn G k k i) = ∑ a, T.R i a * ∑ k, G k k a := by
  simp only [T.connection_swap23 G _ i, trace_connection_middle]

private theorem contract_derivative_second (D : Axis → Axis → Axis → Axis → ℂ)
    (i j : Axis) :
    (∑ k, ∑ a, T.R j a * T.conn (D a) k i k) =
      T.mat (Matrix.of fun b d => ∑ a, D d a b a) i j := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, trace_connection_middle, matrix_entries, Matrix.of_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun a _ => by ring

private theorem contract_product_first (G : Axis → Axis → Axis → ℂ) (i j : Axis) :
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
      apply congrArg (fun A : MetricMatrix => T.mat A i j)
      ext b d
      simp only [Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_comm

private theorem trace_product_entries (A B : MetricMatrix) :
    (∑ k, ∑ l, T.mat A k l * T.mat B l k) = ∑ k, ∑ l, A k l * B l k := by
  have h : (T.mat A * T.mat B).trace = (A * B).trace := by
    rw [← T.mat_mul, T.mat_trace]
  simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply] using h

private theorem contract_product_second (G : Axis → Axis → Axis → ℂ) (i j : Axis) :
    (∑ k, ∑ l, T.conn G k j l * T.conn G l i k) =
      T.mat (Matrix.of fun b d => ∑ k, ∑ l, G k d l * G l b k) i j := by
  let A (a : Axis) : MetricMatrix := Matrix.of fun u v => G u a v
  have he (k l : Axis) :
      T.conn G k j l * T.conn G l i k =
        ∑ b, ∑ d, (T.R i b * T.R j d) * (T.mat (A d) k l * T.mat (A b) l k) := by
    rw [T.connection_middle G k j l, T.connection_middle G l i k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by dsimp only [A]; ring
  have hs (F : Axis → Axis → Axis → Axis → ℂ) :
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
    (G : Axis → Axis → Axis → ℂ) (D : Axis → Axis → Axis → Axis → ℂ) (i j : Axis) :
    (∑ k, ((∑ a, T.R k a * T.conn (D a) k i j) -
      (∑ a, T.R j a * T.conn (D a) k i k) +
      ∑ l, (T.conn G k k l * T.conn G l i j - T.conn G k j l * T.conn G l i k))) =
    T.mat (Matrix.of fun b d => ∑ k, (D k k b d - D d k b k +
      ∑ l, (G k k l * G l b d - G k d l * G l b k))) i j := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    T.contract_derivative_first, T.contract_derivative_second,
    T.contract_product_first, T.contract_product_second, matrix_entries, Matrix.of_apply,
    mul_add, mul_sub]

/-- Rotate one further derivative index. -/
private def lift {E : Type*} [AddCommGroup E] [Module ℂ E] (L : E →ₗ[ℂ] E) :
    (Axis → E) →ₗ[ℂ] (Axis → E) where
  toFun f i := ∑ a, T.R i a • L (f a)
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' z f := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

private def onMatrices : MetricMatrix →ₗ[ℂ] MetricMatrix :=
  ⟨⟨T.mat, T.mat_add⟩, T.mat_smul⟩

def first : MetricFirst →ₗ[ℂ] MetricFirst := T.lift T.onMatrices
def second : MetricSecond →ₗ[ℂ] MetricSecond := T.lift T.first

theorem first_apply (D : MetricFirst) (i : Axis) :
    T.first D i = ∑ a, T.R i a • T.mat (D a) := rfl

theorem second_apply (D : MetricSecond) (i : Axis) :
    T.second D i = ∑ a, T.R i a • T.first (D a) := rfl

private theorem first_entries (D : MetricFirst) (i j k : Axis) :
    T.first D i j k = T.conn (fun a b d => D a b d) i j k := by
  simp only [first_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, conn]
  rfl

private theorem numerator_first (D : MetricFirst) (b i j : Axis) :
    connectionNumerator (T.first D) b i j = T.conn (connectionNumerator D) b i j := by
  let G := fun a p q => D a p q
  change T.first D i b j + T.first D j b i - T.first D b i j = _
  simp only [T.first_entries]
  rw [T.connection_swap12 G b i j, T.connection_swap12 G b j i,
    T.connection_swap23 (fun a p q => G p a q) b i j]
  simp only [G, connectionNumerator, connection_entries, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem connection_first (B : MetricMatrix) (D : MetricFirst) (a i j : Axis) :
    connectionJet (T.mat B) (T.first D) a i j = T.conn (connectionJet B D) a i j := by
  simp only [connectionJet, T.numerator_first, T.raise_connection]
  simp only [connection_entries, connectionJet, Finset.sum_div, mul_div_assoc]

private theorem connection_sum_left (B : Axis → MetricMatrix) (D : MetricFirst)
    (w : Axis → ℂ) (a i j : Axis) :
    connectionJet (∑ d, w d • B d) D a i j =
      ∑ d, w d * connectionJet (B d) D a i j := by
  simp only [connectionJet, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, ← mul_div_assoc, Finset.mul_sum, mul_assoc, Finset.sum_div]
  exact Finset.sum_comm

private theorem connection_sum_right (B : MetricMatrix) (D : Axis → MetricFirst)
    (w : Axis → ℂ) (a i j : Axis) :
    connectionJet B (∑ d, w d • D d) a i j =
      ∑ d, w d * connectionJet B (D d) a i j := by
  have he (b : Axis) : connectionNumerator (∑ d, w d • D d) b i j =
      ∑ d, w d * connectionNumerator (D d) b i j := by
    simp only [connectionNumerator, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  simp only [connectionJet, he, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring

private theorem connection_derivative (B : MetricMatrix) (D : MetricFirst)
    (DD : MetricSecond) (d a i j : Axis) :
    connectionDerivativeJet B D DD d a i j =
      connectionJet (-(B * D d * B)) D a i j + connectionJet B (DD d) a i j := by
  rw [connectionDerivativeJet, connectionJet, connectionJet, Finset.sum_add_distrib, add_div]

private theorem derivative_second (B : MetricMatrix) (D : MetricFirst)
    (DD : MetricSecond) (d a i j : Axis) :
    connectionDerivativeJet (T.mat B) (T.first D) (T.second DD) d a i j =
      ∑ e, T.R d e * T.conn (connectionDerivativeJet B D DD e) a i j := by
  have hm : -(T.mat B * T.first D d * T.mat B) =
      ∑ e, T.R d e • T.mat (-(B * D e * B)) := by
    simp only [T.first_apply, Finset.mul_sum, Finset.sum_mul, T.mat_neg, T.mat_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_neg, Finset.sum_neg_distrib]
  rw [connection_derivative, hm, T.second_apply, connection_sum_left, connection_sum_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_add, T.connection_first, T.connection_first]
  simp only [connection_entries, connection_derivative, mul_add, Finset.sum_add_distrib]

private theorem curvature (A : MetricMatrix) (D : MetricFirst) (DD : MetricSecond) :
    curvatureJet (T.mat A) (T.first D) (T.second DD) = curvatureJet A D DD := by
  simp only [curvatureJet, T.mat_det, T.mat_inv, T.derivative_second, T.connection_first,
    T.transform_ricci_entry]
  exact congrArg (A.det ^ (1/2 : ℂ) * ·) (T.mat_dot A⁻¹ _)

/-- Simultaneous action on both metric jets and the momentum tensor. -/
def jet : CubicJet →ₗ[ℂ] CubicJet where
  toFun z := (T.mat z.1, T.first z.2.1, T.second z.2.2.1, T.mat z.2.2.2)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, mat_add, map_add]; rfl
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, mat_smul, map_smul]
    rfl

private theorem jet_invariant (z : CubicJet) : cubicJetFun (T.jet z) = cubicJetFun z := by
  change (T.mat z.1 * T.mat z.2.2.2 * T.mat z.2.2.2).trace -
    2 * curvatureJet (1 + T.mat z.1) (T.first z.2.1) (T.second z.2.2.1) = _
  rw [← T.mat_mul, ← T.mat_mul, T.mat_trace, ← T.mat_one, ← T.mat_add, T.curvature]
  rfl

theorem cubic_differential (z : CubicJet) :
    cubicJetDifferential (fun _ => T.jet z) = cubicJetDifferential (fun _ => z) := by
  rw [← cubicJet_line_derivative, ← cubicJet_line_derivative]
  simp_rw [← map_smul, T.jet_invariant]

end CubicRotation
end QG.Scalar.Scattering
