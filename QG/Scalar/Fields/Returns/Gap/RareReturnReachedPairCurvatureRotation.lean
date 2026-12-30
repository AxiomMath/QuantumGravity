import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairJetMate

/-! Complex matrix contractions for the Cartesian curvature jet.
The finite-index contraction proofs follow Geometry.ConnectionRotation. -/

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cubicJet_line_derivative from QG.Boson.Symbol.CubicJet
open private connectionNumerator connectionJet connectionDerivativeJet from QG.Boson.Symbol.Curvature

private structure ComplexCartesianRotation where
  R : MetricMatrix
  ortho : Rᵀ * R = 1
  ortho' : R * Rᵀ = 1

namespace ComplexCartesianRotation

variable (T : ComplexCartesianRotation)

private def mat (A : MetricMatrix) : MetricMatrix := T.R * A * T.Rᵀ

private def conn (G : Axis → Axis → Axis → ℂ) (i j k : Axis) : ℂ :=
  ∑ a, T.R i a * T.mat (Matrix.of (G a)) j k

private theorem mat_mul (A B : MetricMatrix) : T.mat (A * B) = T.mat A * T.mat B := by
  simp only [mat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T.Rᵀ T.R, T.ortho, Matrix.one_mul]

private theorem mat_trace (A : MetricMatrix) : (T.mat A).trace = A.trace := by
  rw [mat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, T.ortho, Matrix.one_mul]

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

private theorem mat_one : T.mat 1 = 1 := by rw [mat, Matrix.mul_one, T.ortho']

private theorem mat_add (A B : MetricMatrix) : T.mat (A + B) = T.mat A + T.mat B := by
  simp only [mat, Matrix.mul_add, Matrix.add_mul]

private theorem mat_neg (A : MetricMatrix) : T.mat (-A) = -T.mat A := by
  simp only [mat, Matrix.mul_neg, Matrix.neg_mul]

private theorem mat_smul (s : ℂ) (A : MetricMatrix) : T.mat (s • A) = s • T.mat A := by
  simp only [mat, Matrix.mul_smul, Matrix.smul_mul]

private theorem matrix_entries (A : MetricMatrix) (i j : Axis) :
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


private def first (D : MetricFirst) : MetricFirst :=
  fun i => ∑ a, T.R i a • T.mat (D a)

private def second (DD : MetricSecond) : MetricSecond :=
  fun i => ∑ a, T.R i a • T.first (DD a)

private theorem first_entry (D : MetricFirst) (i j k : Axis) :
    T.first D i j k = T.conn (fun a b d => D a b d) i j k := by
  simp only [first, conn, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

private theorem numerator_rotate (D : MetricFirst) (b i j : Axis) :
    connectionNumerator (T.first D) b i j =
      T.conn (fun a p q => connectionNumerator D a p q) b i j := by
  let F : Axis → Axis → Axis → ℂ := fun a p q => D a p q
  change T.first D i b j + T.first D j b i - T.first D b i j = _
  simp only [T.first_entry]
  change T.conn F i b j + T.conn F j b i - T.conn F b i j = _
  rw [T.connection_swap12 F b i j, T.connection_swap12 F b j i,
    T.connection_swap23 (fun a p q => F p a q) b i j]
  simp only [connectionNumerator, connection_entries, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← mul_add, ← mul_sub, F]

private theorem connection_rotate (B : MetricMatrix) (D : MetricFirst) (a i j : Axis) :
    connectionJet (T.mat B) (T.first D) a i j =
      T.conn (connectionJet B D) a i j := by
  unfold connectionJet
  simp only [T.numerator_rotate, T.raise_connection]
  simp only [connection_entries, Finset.sum_div, mul_div_assoc]

private theorem connection_sum_left {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (B : ι → MetricMatrix) (D : MetricFirst) (a i j : Axis) :
    connectionJet (∑ t, p t • B t) D a i j = ∑ t, p t * connectionJet (B t) D a i j := by
  simp only [connectionJet, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

private theorem connection_sum_right {ι : Type*} [Fintype ι] (p : ι → ℂ)
    (B : MetricMatrix) (D : ι → MetricFirst) (a i j : Axis) :
    connectionJet B (∑ t, p t • D t) a i j = ∑ t, p t * connectionJet B (D t) a i j := by
  simp only [connectionJet, connectionNumerator, Finset.sum_apply, Matrix.sum_apply,
    Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← mul_add, ← mul_sub, Finset.mul_sum, ← mul_div_assoc,
    ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

private theorem connectionDerivative_split (B : MetricMatrix) (D : MetricFirst)
    (DD : MetricSecond) (e a i j : Axis) :
    connectionDerivativeJet B D DD e a i j = connectionJet (-(B * D e * B)) D a i j +
      connectionJet B (DD e) a i j := by
  simp only [connectionDerivativeJet, connectionJet, Finset.sum_add_distrib, add_div]

private theorem connectionDerivative_rotate (B : MetricMatrix) (D : MetricFirst)
    (DD : MetricSecond) (e a i j : Axis) :
    connectionDerivativeJet (T.mat B) (T.first D) (T.second DD) e a i j =
      ∑ b, T.R e b * T.conn (connectionDerivativeJet B D DD b) a i j := by
  have h : -(T.mat B * T.first D e * T.mat B) =
      ∑ b, T.R e b • T.mat (-(B * D b * B)) := by
    simp only [first, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← T.mat_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [T.mat_neg, smul_neg]
  rw [connectionDerivative_split, h, connection_sum_left, second, connection_sum_right,
    ← Finset.sum_add_distrib]
  simp only [T.connection_rotate, connectionDerivative_split,
    conn, matrix_entries, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    mul_add]

private theorem mat_pair (X Y : MetricMatrix) :
    (∑ i, ∑ j, T.mat X i j * T.mat Y i j) = ∑ i, ∑ j, X i j * Y i j := by
  have h := T.trace_product_entries X Yᵀ
  rw [← T.mat_transpose] at h
  simpa only [Matrix.transpose_apply] using h

private theorem curvature_rotate (A : MetricMatrix) (D : MetricFirst) (DD : MetricSecond) :
    curvatureJet (T.mat A) (T.first D) (T.second DD) = curvatureJet A D DD := by
  let B := A⁻¹
  let G := connectionJet B D
  let C := connectionDerivativeJet B D DD
  let Ric : MetricMatrix := Matrix.of fun i j => ∑ k,
    (C k k i j - C j k i k + ∑ l, (G k k l * G l i j - G k j l * G l i k))
  have h (i j : Axis) := T.transform_ricci_entry G C i j
  simp only [curvatureJet, T.mat_det, T.mat_inv, T.connection_rotate,
    T.connectionDerivative_rotate]
  change A.det ^ (1 / 2 : ℂ) * (∑ i, ∑ j, T.mat B i j * _) =
    A.det ^ (1 / 2 : ℂ) * (∑ i, ∑ j, B i j * Ric i j)
  congr 1
  calc
    _ = ∑ i, ∑ j, T.mat B i j * T.mat Ric i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun z : ℂ => T.mat B i j * z) (h i j)
    _ = _ := T.mat_pair B Ric

private def jet (z : CubicJet) : CubicJet :=
  (T.mat z.1, T.first z.2.1, T.second z.2.2.1, T.mat z.2.2.2)

private theorem cubicJetFun_rotate (z : CubicJet) : cubicJetFun (T.jet z) = cubicJetFun z := by
  unfold cubicJetFun
  change (T.mat z.1 * T.mat z.2.2.2 * T.mat z.2.2.2).trace - 2 *
    curvatureJet (1 + T.mat z.1) (T.first z.2.1) (T.second z.2.2.1) = _
  rw [← T.mat_mul, ← T.mat_mul, T.mat_trace,
    ← T.mat_one, ← T.mat_add, T.curvature_rotate]
  rw [T.mat_one]

private theorem first_add (A B : MetricFirst) : T.first (A+B) = T.first A + T.first B := by
  funext e
  simp only [first, Pi.add_apply, T.mat_add, smul_add, Finset.sum_add_distrib]

private theorem first_smul (s : ℂ) (A : MetricFirst) : T.first (s • A) = s • T.first A := by
  funext e
  simp only [first, Pi.smul_apply, T.mat_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ => smul_comm _ _ _

private theorem second_add (A B : MetricSecond) : T.second (A+B) = T.second A + T.second B := by
  funext e
  simp only [second, Pi.add_apply, T.first_add, smul_add, Finset.sum_add_distrib]

private theorem second_smul (s : ℂ) (A : MetricSecond) : T.second (s • A) = s • T.second A := by
  funext e
  simp only [second, Pi.smul_apply, T.first_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ => smul_comm _ _ _

private def jetLinear : CubicJet →ₗ[ℂ] CubicJet where
  toFun := T.jet
  map_add' x y := by
    simp only [jet, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
      T.mat_add, T.first_add, T.second_add]
  map_smul' s x := by
    simp only [RingHom.id_apply, jet, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk,
      T.mat_smul, T.first_smul, T.second_smul]

private theorem cubicJet_diagonal_rotate (z : CubicJet) :
    cubicJetDifferential (fun _ => T.jetLinear z) = cubicJetDifferential (fun _ => z) := by
  have h : (fun t : ℝ => cubicJetFun ((t : ℂ) • T.jetLinear z)) =
      (fun t : ℝ => cubicJetFun ((t : ℂ) • z)) := by
    funext t
    rw [← map_smul]
    exact T.cubicJetFun_rotate _
  rw [← cubicJet_line_derivative, ← cubicJet_line_derivative, h]

private theorem cubicJet_polarized_rotate (z : Fin 3 → CubicJet) :
    symmetrizedTrilinear cubicJetDifferential (fun j => T.jetLinear (z j)) =
      symmetrizedTrilinear cubicJetDifferential z := by
  erw [← cube_alternating cubicJetDifferential (fun j => T.jetLinear (z j)),
    ← cube_alternating cubicJetDifferential z]
  simp only [← map_sum]
  exact Finset.sum_congr rfl fun A _ => congrArg ((-1 : ℂ) ^ (3 - A.card) * ·)
    (T.cubicJet_diagonal_rotate (∑ j ∈ A, z j))

end ComplexCartesianRotation

open QG.Geometry QG.Scalar.Records QG.Scalar.Binding
open BindingSourceRotation (spinEntry)
open private BindingSourceRotation.spatialMatrix BindingSourceRotation.spatialMatrix_coord from
  QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
open private phaseDirection legJet from QG.Boson.Symbol.PlaneJet

private def complexRotation (R : Space3 ≃ₗᵢ[ℝ] Space3) : ComplexCartesianRotation where
  R := BindingSourceRotation.spatialMatrix R
  ortho := by
    ext i j
    have h := congrArg (fun A : Mat3 => (A i j : ℂ)) (axisRotation R).ortho
    have hR : (axisRotation R).rotation = R := rfl
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite, Complex.ofReal_zero, Complex.ofReal_one, BindingSourceRotation.spatialMatrix,
      SpatialSimilarity.R, Matrix.of_apply, hR] using h
  ortho' := by
    ext i j
    have h := congrArg (fun A : Mat3 => (A i j : ℂ)) (axisRotation R).ortho'
    have hR : (axisRotation R).rotation = R := rfl
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite, Complex.ofReal_zero, Complex.ofReal_one, BindingSourceRotation.spatialMatrix,
      SpatialSimilarity.R, Matrix.of_apply, hR] using h

private def rotateFibre (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Fibre) : Fibre :=
  fun a => ∑ b, spinEntry R a b * u b

private theorem tensorEntries_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Fibre) :
    tensorEntries (rotateFibre R u) = (complexRotation R).mat (tensorEntries u) := by
  ext i j
  rw [(complexRotation R).matrix_entries]
  simp only [tensorEntries, rotateFibre, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    spinEntry, tt, zero_mul, Finset.sum_const_zero, add_zero, complexRotation, BindingSourceRotation.spatialMatrix]

private theorem phaseDirection_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (r : ℝ) (k : Space3) (i : Axis) :
    (∑ d, BindingSourceRotation.spatialMatrix R i d * (phaseDirection k d / r)) = phaseDirection (R k) i / r := by
  calc
    _ = (Complex.I * (∑ d, BindingSourceRotation.spatialMatrix R i d * (k d : ℂ))) / r := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun d _ => by simp only [phaseDirection]; ring
    _ = _ := by rw [BindingSourceRotation.spatialMatrix_coord]; rfl

private theorem first_plane (T : ComplexCartesianRotation) (p : Axis → ℂ) (A : MetricMatrix)
    (i : Axis) :
    T.first (fun d => p d • A) i = (∑ d, T.R i d * p d) • T.mat A := by
  simp only [ComplexCartesianRotation.first, T.mat_smul, smul_smul, Finset.sum_smul]

private theorem second_plane (T : ComplexCartesianRotation) (p : Axis → ℂ) (A : MetricMatrix)
    (i j : Axis) :
    T.second (fun e d => (p e * p d) • A) i j =
      ((∑ e, T.R i e * p e) * (∑ d, T.R j d * p d)) • T.mat A := by
  simp only [ComplexCartesianRotation.second, Finset.sum_apply, Pi.smul_apply]
  have h (e : Axis) : T.first (fun d => (p e * p d) • A) j =
      p e • ((∑ d, T.R j d * p d) • T.mat A) := by
    rw [show (fun d => (p e * p d) • A) = p e • (fun d => p d • A) from
      funext fun d => (smul_smul (p e) (p d) A).symm, T.first_smul]
    exact congrArg (p e • ·) (first_plane T p A j)
  rw [Finset.sum_mul, Finset.sum_smul]
  simp only [h, smul_smul, mul_assoc]

private theorem normalizedLeg_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (r : ℝ) (k : Space3)
    (u : Fibre) :
    normalizedLeg r (R k) (rotateFibre R u) =
      (complexRotation R).jetLinear (normalizedLeg r k u) := by
  let T := complexRotation R
  let p : Axis → ℂ := fun d => phaseDirection k d / r
  have h (i : Axis) : (∑ d, T.R i d * p d) = phaseDirection (R k) i / r :=
    phaseDirection_rotate R r k i
  rw [normalizedLeg_apply, normalizedLeg_apply]
  change (tensorEntries (rotateFibre R u),
    (fun d => (phaseDirection (R k) d / r) • tensorEntries (rotateFibre R u)),
    (fun e d => ((phaseDirection (R k) e / r) * (phaseDirection (R k) d / r)) •
      tensorEntries (rotateFibre R u)),
    (Complex.I * (‖R k‖ / r) : ℂ) • tensorEntries (rotateFibre R u)) =
    (T.mat (tensorEntries u), T.first (fun d => p d • tensorEntries u),
      T.second (fun e d => (p e * p d) • tensorEntries u),
      T.mat ((Complex.I * (‖k‖ / r) : ℂ) • tensorEntries u))
  rw [tensorEntries_rotate, R.norm_map, T.mat_smul,
    show T.first (fun d => p d • tensorEntries u) =
      (fun i => (phaseDirection (R k) i / r) • T.mat (tensorEntries u)) from by
        funext i
        rw [first_plane T, h],
    show T.second (fun e d => (p e * p d) • tensorEntries u) =
      (fun i j => ((phaseDirection (R k) i / r) * (phaseDirection (R k) j / r)) •
        T.mat (tensorEntries u)) from by
        funext i j
        rw [second_plane T, h, h]]

open private tensorSplitMomenta tensorSplitJet tensorSplitSigns tensorSplitNormalization
  tensorSplitRadialFactor signedMomentumJet from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol

private def signedLeg (s : ℂ) : CubicJet →L[ℂ] CubicJet :=
  ({ toFun := signedMomentumJet s
     map_add' := by
       intro x y
       simp only [signedMomentumJet, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, smul_add]
     map_smul' := by
       intro c v
       simp only [signedMomentumJet, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
       rw [smul_comm s c] } : CubicJet →ₗ[ℂ] CubicJet).toContinuousLinearMap

private theorem signedLeg_rotate (T : ComplexCartesianRotation) (s : ℂ) (z : CubicJet) :
    signedLeg s (T.jetLinear z) = T.jetLinear (signedLeg s z) := by
  change (T.mat z.1, T.first z.2.1, T.second z.2.2.1, s • T.mat z.2.2.2) =
    (T.mat z.1, T.first z.2.1, T.second z.2.2.1, T.mat (s • z.2.2.2))
  rw [T.mat_smul]

private def fibreVertex (c : Constants) (z : Space3 × Space3) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 3 => Fibre) ℂ :=
  let k := tensorSplitMomenta z
  let A (j : Fin 3) := normalizedLeg (momentumRadius k) (k j)
  (↑(tensorSplitNormalization c * tensorSplitRadialFactor z) : ℂ) •
    (tensorSplitJet.compContinuousLinearMap (fun j => (signedLeg (tensorSplitSigns j)).comp (A j)) +
      (↑(rareSplitGap z / momentumRadius k) : ℂ) • tensorSplitJet.compContinuousLinearMap A)

private theorem fibreVertex_basis (c : Constants) (z : Space3 × Space3) (s : Spins 3) :
    fibreVertex c z (fun j => symbolUnit (s j)) = rareReturn_tensorTensorVertex c s z := rfl

private theorem tensorSplitMomenta_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3 × Space3)
    (j : Fin 3) :
    tensorSplitMomenta (R z.1, R z.2) j = R (tensorSplitMomenta z j) := by
  fin_cases j <;> simp [tensorSplitMomenta, map_add]

private theorem tensorSplitRadius_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3 × Space3) :
    momentumRadius (tensorSplitMomenta (R z.1, R z.2)) =
      momentumRadius (tensorSplitMomenta z) := by
  simp only [momentumRadius, tensorSplitMomenta_rotate, R.norm_map]

private theorem splitGap_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : Space3 × Space3) :
    rareSplitGap (R z.1, R z.2) = rareSplitGap z := by
  simp only [rareSplitGap, ← map_add, R.norm_map]

private theorem tensorSplitRadialFactor_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (z : Space3 × Space3) :
    tensorSplitRadialFactor (R z.1, R z.2) = tensorSplitRadialFactor z := by
  simp only [tensorSplitRadialFactor, tensorSplitRadius_rotate, ← map_add, R.norm_map]

/-- Simultaneous spatial rotation of the three physical legs preserves the complete
normalized signed tensor splitting vertex, including its shear-bracket term. -/
private theorem fibreVertex_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants)
    (z : Space3 × Space3) (u : Fin 3 → Fibre) :
    fibreVertex c (R z.1, R z.2) (fun j => rotateFibre R (u j)) = fibreVertex c z u := by
  let T := complexRotation R
  let A (j : Fin 3) := normalizedLeg (momentumRadius (tensorSplitMomenta z))
    (tensorSplitMomenta z j) (u j)
  have h (j : Fin 3) :
      normalizedLeg (momentumRadius (tensorSplitMomenta (R z.1, R z.2)))
        (tensorSplitMomenta (R z.1, R z.2) j) (rotateFibre R (u j)) = T.jetLinear (A j) := by
    rw [tensorSplitRadius_rotate, tensorSplitMomenta_rotate]
    exact normalizedLeg_rotate R _ _ _
  let zp := (R z.1, R z.2)
  let B (j : Fin 3) := normalizedLeg (momentumRadius (tensorSplitMomenta zp))
    (tensorSplitMomenta zp j) (rotateFibre R (u j))
  change (↑(tensorSplitNormalization c * tensorSplitRadialFactor zp) : ℂ) •
    (tensorSplitJet (fun j => signedLeg (tensorSplitSigns j) (B j)) +
      (↑(rareSplitGap zp / momentumRadius (tensorSplitMomenta zp)) : ℂ) • tensorSplitJet B) =
    (↑(tensorSplitNormalization c * tensorSplitRadialFactor z) : ℂ) •
    (tensorSplitJet (fun j => signedLeg (tensorSplitSigns j) (A j)) +
      (↑(rareSplitGap z / momentumRadius (tensorSplitMomenta z)) : ℂ) • tensorSplitJet A)
  unfold zp
  rw [tensorSplitRadialFactor_rotate, splitGap_rotate, tensorSplitRadius_rotate]
  have he : B = fun j => T.jetLinear (A j) := funext h
  rw [he]
  simp_rw [signedLeg_rotate]
  rw [show tensorSplitJet (fun j => T.jetLinear (signedLeg (tensorSplitSigns j) (A j))) =
    tensorSplitJet (fun j => signedLeg (tensorSplitSigns j) (A j)) from
      T.cubicJet_polarized_rotate _, show tensorSplitJet (fun j => T.jetLinear (A j)) =
    tensorSplitJet A from T.cubicJet_polarized_rotate _]

private def tensorSpan (u : Fibre) : Fibre :=
  ∑ a : Axis × Axis, u (tt a.1 a.2) • symbolUnit (tt a.1 a.2)

private theorem tensorEntries_tensorSpan (u : Fibre) :
    tensorEntries (tensorSpan u) = tensorEntries u := by
  ext i j
  simp [tensorEntries, tensorSpan, symbolUnit, tt, Pi.single_apply]

private theorem fibreVertex_tensorSpan (c : Constants) (z : Space3 × Space3) (u : Fin 3 → Fibre) :
    fibreVertex c z (fun j => tensorSpan (u j)) = fibreVertex c z u := by
  unfold fibreVertex
  have h (j : Fin 3) :
      normalizedLeg (momentumRadius (tensorSplitMomenta z)) (tensorSplitMomenta z j)
        (tensorSpan (u j)) =
      normalizedLeg (momentumRadius (tensorSplitMomenta z)) (tensorSplitMomenta z j) (u j) := by
    simp only [normalizedLeg_apply, legJet, tensorEntries_tensorSpan]
  change (↑(tensorSplitNormalization c * tensorSplitRadialFactor z) : ℂ) •
    (tensorSplitJet (fun j => signedLeg (tensorSplitSigns j)
        (normalizedLeg _ _ (tensorSpan (u j)))) +
      (↑(rareSplitGap z / momentumRadius (tensorSplitMomenta z)) : ℂ) •
        tensorSplitJet (fun j => normalizedLeg _ _ (tensorSpan (u j)))) = _
  simp only [h]
  rfl

private theorem fibreVertex_expand (c : Constants) (z : Space3 × Space3) (u : Fin 3 → Fibre) :
    fibreVertex c z u =
      ∑ a : Fin 3 → Axis × Axis,
        (∏ j, u j (tt (a j).1 (a j).2)) *
          rareReturn_tensorTensorVertex c (fun j => tt (a j).1 (a j).2) z := by
  rw [← fibreVertex_tensorSpan c z u]
  unfold tensorSpan
  rw [(fibreVertex c z).map_sum (fun (j : Fin 3) (a : Axis × Axis) => u j (tt a.1 a.2) • symbolUnit (tt a.1 a.2))]
  simp only [ContinuousMultilinearMap.map_smul_univ, fibreVertex_basis, smul_eq_mul]

open QG.Boson.TensorTests
open private vacancyInverse_rest vacancyRest_momentum from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private inverseBoost_inverseBoost from QG.Boson.Boost
open private rotation_screenCoordinate spatialEntry from QG.Scalar.Geometry.Normalization.Blocks
open private screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

private theorem componentEntry_eq_spinEntry (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (a b : Component) :
    (QG.Scalar.Geometry.componentEntry A a b : ℂ) =
      spinEntry (vacancyLorentzRotation A hA).val a b := by
  have h (i j : Axis) : spatialEntry A i j = (vacancyLorentzRotation A hA).val (axis j) i :=
    rfl
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨r,s⟩ | ⟨⟩ <;>
    simp only [QG.Scalar.Geometry.componentEntry, spinEntry, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_zero, h]

private theorem rotate_screenCoordinate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    {k : Space3} (hk : k ≠ 0) (a : Component) :
    let R := (vacancyLorentzRotation A hA).val
    screenCoordinate a (R k) =
      rotateFibre R (∑ b, spinEntry R a b • screenCoordinate b k) := by
  intro R
  have hm : momentumMap A k = R k := vacancyRest_momentum A hA k
  rw [← hm]
  have hz := momentum_ne_zero A hk
  have hback := transportFibre_inverse (inverseBoost A) hz
    (screenCoordinate_screen a (momentumMap A k))
  rw [inverseBoost_inverseBoost, momentum_inverse] at hback
  have h := rotation_screenCoordinate (inverseBoost A) (vacancyInverse_rest A hA) hz a
  rw [inverseBoost_inverseBoost, momentum_inverse] at h
  rw [← hback, h]
  simp only [componentEntry_eq_spinEntry A hA]
  funext b
  have hs : Screen k (∑ d, spinEntry R a d • screenCoordinate d k) :=
    Finset.sum_induction _ (fun u => Screen k u) (fun _ _ => screen_add) (screen_zero k)
      (fun d _ => screen_smul _ (screenCoordinate_screen d k))
  exact BindingSourceRotation.transportFibre_rest A hA hs b

private def screenedVertex (c : Constants) (z : Space3 × Space3) (a b : Component) (u : Fibre) : ℂ :=
  fibreVertex c z ![screenCoordinate a z.1, screenCoordinate b z.2, u]

private def tensorTriples : (Fin 3 → Axis × Axis) ≃
    (Axis × Axis) × (Axis × Axis) × (Axis × Axis) where
  toFun a := (a 0,a 1,a 2)
  invFun a := ![a.1,a.2.1,a.2.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem screenedVertex_expand (c : Constants) (z : Space3 × Space3) (a b : Component)
    (u : Fibre) :
    screenedVertex c z a b u = ∑ i : Axis, ∑ j : Axis,
      rareReturn_tensorTensorScreened c i j a b z * u (tt i j) := by
  unfold screenedVertex
  rw [fibreVertex_expand, ← Equiv.sum_comp tensorTriples.symm]
  let F (x y q : Axis × Axis) :=
    screenCoordinate a z.1 (tt x.1 x.2) *
      screenCoordinate b z.2 (tt y.1 y.2) * u (tt q.1 q.2) *
      rareReturn_tensorTensorVertex c ![tt x.1 x.2,tt y.1 y.2,tt q.1 q.2] z
  calc
    _ = ∑ x, ∑ y, ∑ q, F x y q := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => ?_
      have h : (fun j => tt (tensorTriples.symm (x,y,q) j).1
          (tensorTriples.symm (x,y,q) j).2) = ![tt x.1 x.2,tt y.1 y.2,tt q.1 q.2] := by
        funext i
        fin_cases i <;> rfl
      rw [h, Fin.prod_univ_three]
      rfl
    _ = ∑ x, ∑ q, ∑ y, F x y q := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ q, ∑ x, ∑ y, F x y q := Finset.sum_comm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [rareReturn_tensorTensorScreened, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          dsimp only [F]
          rw [screenCoordinate_symmetric a (tt x.1 x.2), screenCoordinate_symmetric b (tt y.1 y.2)]
          ring

private theorem fibreVertex_first_eq (c : Constants) (z : Space3 × Space3) (u v w : Fibre) :
    ((fibreVertex c z).toContinuousLinearMap ![0,v,w] 0) u = fibreVertex c z ![u,v,w] := by
  apply congrArg (fibreVertex c z)
  funext i
  fin_cases i <;> rfl

private theorem fibreVertex_second_eq (c : Constants) (z : Space3 × Space3) (u v w : Fibre) :
    ((fibreVertex c z).toContinuousLinearMap ![u,0,w] 1) v = fibreVertex c z ![u,v,w] := by
  apply congrArg (fibreVertex c z)
  funext i
  fin_cases i <;> rfl

private theorem screenedVertex_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (c : Constants)
    (z : Space3 × Space3) (hx : z.1 ≠ 0) (hy : z.2 ≠ 0) (a b : Component) (u : Fibre) :
    let R := (vacancyLorentzRotation A hA).val
    screenedVertex c (R z.1, R z.2) a b (rotateFibre R u) =
      ∑ x, ∑ y, (spinEntry R a x * spinEntry R b y) * screenedVertex c z x y u := by
  intro R
  let G (x : Component) := screenCoordinate x z.1
  let K (y : Component) := screenCoordinate y z.2
  let v := ∑ x, spinEntry R a x • G x
  let w := ∑ y, spinEntry R b y • K y
  have h₀ : screenCoordinate a (R z.1) = rotateFibre R v := rotate_screenCoordinate A hA hx a
  have h₁ : screenCoordinate b (R z.2) = rotateFibre R w := rotate_screenCoordinate A hA hy b
  unfold screenedVertex
  rw [h₀, h₁]
  have h : ![rotateFibre R v, rotateFibre R w, rotateFibre R u] =
      (fun j => rotateFibre R (![v,w,u] j)) := by
    funext i
    fin_cases i <;> rfl
  rw [h, fibreVertex_rotate]
  rw [← fibreVertex_first_eq, show v = ∑ x, spinEntry R a x • G x from rfl, map_sum]
  simp only [map_smul, fibreVertex_first_eq, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← fibreVertex_second_eq, show w = ∑ y, spinEntry R b y • K y from rfl, map_sum]
  simp only [map_smul, fibreVertex_second_eq, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rfl

open private axisRotation_rankOne from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private openingKernel_rotate gapShell_rotate from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private splittingSum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock

private theorem pairPrefactor_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants)
    (z : Space3 × Space3) (i j : Axis) :
    rarePairPrefactor c (R z.1, R z.2) i j =
      (complexRotation R).mat (Matrix.of fun a b => rarePairPrefactor c z a b) i j := by
  let v := z.1 + z.2
  let M := vecMulVec (fun i => v i) (fun i => v i)
  have h := entrance_TTproject_rotation R z.1 M
  rw [show (axisRotation R).mat M = vecMulVec (fun i => R v i) (fun i => R v i) from
    axisRotation_rankOne R v v] at h
  have h' :
      TTproject (R z.1) (Matrix.of fun a b => (R v) a * (R v) b) i j =
        ∑ a, ∑ b, ((R (axis a) i) * (R (axis b) j)) * TTproject z.1 M a b := by
    change (TTproject (R z.1) (vecMulVec (fun i => R v i) (fun i => R v i))) i j = _
    rw [h]
    simp only [SpatialSimilarity.mat, SpatialSimilarity.R, mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change R (axis a) i * TTproject z.1 M a b * R (axis b) j = _
    ring
  rw [(complexRotation R).matrix_entries]
  unfold rarePairPrefactor
  change ((-c.kappa * Real.sqrt c.hbar *
    TTproject (R z.1) (Matrix.of fun a b => (R z.1 + R z.2) a * (R z.1 + R z.2) b) i j /
      (2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
        Real.sqrt (‖R z.1‖ * ‖R z.2‖ * ‖R z.1 + R z.2‖)) : ℝ) : ℂ) = _
  rw [← map_add, h']
  simp only [R.norm_map, Matrix.of_apply, complexRotation, BindingSourceRotation.spatialMatrix,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [show M = Matrix.of (fun a b => (z.1+z.2) a * (z.1+z.2) b) from rfl]
    ring

private theorem tensorScalarVertex_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants)
    (z : Space3 × Space3) (i j : Axis) :
    rareReturn_tensorScalarVertex c i j (R z.1, R z.2) =
      (complexRotation R).mat (Matrix.of fun a b => rareReturn_tensorScalarVertex c a b z) i j := by
  unfold rareReturn_tensorScalarVertex
  dsimp only
  have hS : splittingSum (R z.1,R z.2) = splittingSum z := by
    simp only [splittingSum, ← map_add, R.norm_map]
  rw [← map_add, ← map_neg, pairPrefactor_rotate R c (z.1+z.2, -z.2) i j, splitGap_rotate, hS]
  simp only [(complexRotation R).matrix_entries, Matrix.of_apply, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem mixedCoefficient_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (z : Space3 × Space3) (i j : Axis) :
    rareReturn_gapMixedCoefficient c cut D n i j (R z.1,R z.2) =
      (complexRotation R).mat (Matrix.of fun a b => rareReturn_gapMixedCoefficient c cut D n a b z)
        i j := by
  rw [(complexRotation R).matrix_entries]
  exact openingKernel_rotate c cut D n R (fun _ _ => 1) z i j

open BindingSourceRotation (spinMix spinWeight)
open private spinTripleEquiv from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private scalarTripleSpin from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation

private theorem spinEntry_toScalar (R : Space3 ≃ₗᵢ[ℝ] Space3) (a : Component) :
    spinEntry R a sc = if a = sc then 1 else 0 := by
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rfl

private theorem spinMix_two (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Spins 2 → ℂ) (a b : Component) :
    spinMix R u ![a,b] = ∑ x, ∑ y, (spinEntry R a x * spinEntry R b y) * u ![x,y] := by
  unfold spinMix
  rw [← Equiv.sum_comp (finTwoArrowEquiv Component).symm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    change spinWeight R ![a,b] ![x,y] * _ = _
    rw [spinWeight, Fin.prod_univ_two]
    rfl

private theorem spinMix_three (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Spins 3 → ℂ) (s : Spins 3) :
    spinMix R u s =
      ∑ x, ∑ y, ∑ z, (spinEntry R (s 0) x * spinEntry R (s 1) y * spinEntry R (s 2) z) *
        u ![x,y,z] := by
  unfold spinMix
  rw [← Equiv.sum_comp spinTripleEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
    change spinWeight R s ![x,y,z] * _ = _
    rw [spinWeight, Fin.prod_univ_three]
    rfl

private theorem spinMix_scalarLast_two (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Spins 2 → ℂ)
    (a : Component) :
    spinMix R u ![a,sc] = rotateFibre R (fun x => u ![x,sc]) a := by
  have h (b : Component) : spinEntry R sc b = if b = sc then 1 else 0 := by
    rcases b with ⟨i,j⟩ | ⟨⟩ <;> rfl
  rw [spinMix_two]
  simp only [h, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, rotateFibre]

private theorem spinMix_scalarLast_three (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (f : Component → Component → ℂ) (s : Spins 3) :
    spinMix R (fun t => if t 2 = sc then f (t 0) (t 1) else 0) s =
      if s 2 = sc then ∑ x, ∑ y, (spinEntry R (s 0) x * spinEntry R (s 1) y) * f x y
      else 0 := by
  rw [spinMix_three]
  change (∑ x, ∑ y, ∑ z, (spinEntry R (s 0) x * spinEntry R (s 1) y *
    spinEntry R (s 2) z) * (if z = sc then f x y else 0)) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, spinEntry_toScalar]
  by_cases hs : s 2 = sc <;> simp [hs]

private theorem spinMix_scalarMiddle_three (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (f g : Fibre) (s : Spins 3) :
    spinMix R (fun t => if t 1 = sc then f (t 0) * g (t 2) else 0) s =
      if s 1 = sc then rotateFibre R f (s 0) * rotateFibre R g (s 2) else 0 := by
  rw [spinMix_three]
  have h (x : Component) :
      (∑ y, ∑ z, (spinEntry R (s 0) x * spinEntry R (s 1) y * spinEntry R (s 2) z) *
        (if y = sc then f x * g z else 0)) =
      ∑ z, (spinEntry R (s 0) x * spinEntry R (s 1) sc * spinEntry R (s 2) z) * (f x * g z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by simp [mul_ite]
  change (∑ x, ∑ y, ∑ z, (spinEntry R (s 0) x * spinEntry R (s 1) y *
    spinEntry R (s 2) z) * (if y = sc then f x * g z else 0)) = _
  simp_rw [h, spinEntry_toScalar]
  by_cases hs : s 1 = sc
  · simp only [hs, ite_true, mul_one, rotateFibre]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  · simp [hs]

private theorem spinMix_scalarTriple (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : ℂ) (s : Spins 3) :
    spinMix R (fun t => if t = scalarTripleSpin then p else 0) s =
      if s = scalarTripleSpin then p else 0 := by
  simp only [spinMix, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change spinWeight R s (fun _ => sc) * p = if s = (fun _ => sc) then p else 0
  by_cases hs : s = fun _ => sc
  · subst s
    simp [spinWeight, spinEntry_toScalar]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
    have hzero : spinWeight R s (fun _ => sc) = 0 := by
      unfold spinWeight
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [spinEntry_toScalar, hi])
    rw [hzero, zero_mul, ite_eq_right hs]

private theorem spinMix_scale (R : Space3 ≃ₗᵢ[ℝ] Space3) {m : ℕ} (p : ℂ)
    (u : Spins m → ℂ) (s : Spins m) :
    spinMix R (fun t => p * u t) s = p * spinMix R u s := by
  simp only [spinMix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

private theorem spinMix_add (R : Space3 ≃ₗᵢ[ℝ] Space3) {m : ℕ} (u v : Spins m → ℂ)
    (s : Spins m) :
    spinMix R (fun t => u t + v t) s = spinMix R u s + spinMix R v s := by
  simp only [spinMix, mul_add, Finset.sum_add_distrib]

open private physicalTensorTensorRow physicalTensorTensorTerm from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorTensor
open private physicalMixedDaughterRow physicalMixedReplacedPair_qmp from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
open private physicalTensorPair_qmp from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar
open private reachedPairOrderedRow physicalTensorScalarOrderedRow from
  QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact

private def tensorFibre (A : MetricMatrix) : Fibre
  | .inl (i,j) => A i j
  | .inr _ => 0

private theorem rotateFibre_tensorFibre (R : Space3 ≃ₗᵢ[ℝ] Space3) (A : MetricMatrix) :
    rotateFibre R (tensorFibre A) = tensorFibre ((complexRotation R).mat A) := by
  funext a
  rcases a with ⟨i,j⟩ | ⟨⟩
  · have h : tensorEntries (tensorFibre A) = A := rfl
    exact (congrArg (fun M : MetricMatrix => M i j) (tensorEntries_rotate R (tensorFibre A))).trans
      (congrArg (fun M : MetricMatrix => (complexRotation R).mat M i j) h)
  · simp [rotateFibre, tensorFibre, spinEntry, Fintype.sum_sum_type]

private def mixedFibre (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) : Fibre :=
  tensorFibre (Matrix.of fun a b => rareReturn_gapMixedCoefficient c cut D n a b z)

private theorem mixedFibre_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (z : Space3 × Space3) :
    mixedFibre c cut D n (R z.1,R z.2) = rotateFibre R (mixedFibre c cut D n z) := by
  unfold mixedFibre
  rw [rotateFibre_tensorFibre]
  congr 1
  ext i j
  exact mixedCoefficient_rotate R c cut D n z i j

private def mixedDaughters (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) (g : Fibre) (s : Spins 3) : ℂ :=
  if s 1 = sc then mixedFibre c cut D n z (s 0) * tensorFibre (tensorEntries g) (s 2) else 0

private def scalarDaughters (c : Constants) (z : Space3 × Space3) (g : Fibre) (s : Spins 3) : ℂ :=
  if s = scalarTripleSpin then
    ∑ i, ∑ j, rareReturn_tensorScalarVertex c i j z * g (tt i j)
  else 0

private def tensorDaughters (c : Constants) (z : Space3 × Space3) (g : Fibre) (s : Spins 3) : ℂ :=
  if s 2 = sc then screenedVertex c z (s 0) (s 1) g else 0

private theorem mixedDaughters_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (z : Space3 × Space3) (g : Fibre) (s : Spins 3) :
    mixedDaughters c cut D n (R z.1,R z.2) (rotateFibre R g) s =
      spinMix R (mixedDaughters c cut D n z g) s := by
  change _ = spinMix R (fun t => if t 1 = sc then
    mixedFibre c cut D n z (t 0) * tensorFibre (tensorEntries g) (t 2) else 0) s
  rw [spinMix_scalarMiddle_three]
  simp only [mixedDaughters, mixedFibre_rotate, tensorEntries_rotate, rotateFibre_tensorFibre]

private theorem scalarDaughters_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants)
    (z : Space3 × Space3) (g : Fibre) (s : Spins 3) :
    scalarDaughters c (R z.1,R z.2) (rotateFibre R g) s =
      spinMix R (scalarDaughters c z g) s := by
  unfold scalarDaughters
  rw [spinMix_scalarTriple]
  by_cases hs : s = scalarTripleSpin
  · simp only [hs, ite_true]
    have h (i j : Axis) : rotateFibre R g (tt i j) =
        (complexRotation R).mat (tensorEntries g) i j :=
      congrArg (fun M : MetricMatrix => M i j) (tensorEntries_rotate R g)
    simp only [tensorScalarVertex_rotate, h]
    exact (complexRotation R).mat_pair (Matrix.of fun i j => rareReturn_tensorScalarVertex c i j z)
      (tensorEntries g)
  · simp only [hs, ite_false]

private theorem tensorDaughters_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0)) (c : Constants)
    (z : Space3 × Space3) (hx : z.1 ≠ 0) (hy : z.2 ≠ 0) (g : Fibre) (s : Spins 3) :
    let R := (vacancyLorentzRotation A hA).val
    tensorDaughters c (R z.1,R z.2) (rotateFibre R g) s =
      spinMix R (tensorDaughters c z g) s := by
  intro R
  unfold tensorDaughters
  rw [spinMix_scalarLast_three R (fun x y => screenedVertex c z x y g) s,
    screenedVertex_rotate A hA c z hx hy (s 0) (s 1) g]

private def vertexGapWeight (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) : ℂ :=
  (rareReturn_gapShell cut D n z / rareSplitGap z : ℝ)

private def orderedDaughters (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) (u v : Fibre) (s : Spins 3) : ℂ :=
  (2 * Real.sqrt 3 : ℂ) * (mixedDaughters c cut D n z v s +
    vertexGapWeight cut D n z * (scalarDaughters c z u s + tensorDaughters c z u s))

private theorem orderedDaughters_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0)) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (z : Space3 × Space3) (hx : z.1 ≠ 0)
    (hy : z.2 ≠ 0) (u v : Fibre) (s : Spins 3) :
    let R := (vacancyLorentzRotation A hA).val
    orderedDaughters c cut D n (R z.1,R z.2) (rotateFibre R u) (rotateFibre R v) s =
      spinMix R (orderedDaughters c cut D n z u v) s := by
  intro R
  unfold orderedDaughters
  simp only [vertexGapWeight, gapShell_rotate, splitGap_rotate]
  rw [mixedDaughters_rotate, scalarDaughters_rotate, tensorDaughters_rotate A hA c z hx hy,
    spinMix_scale, spinMix_add, spinMix_scale, spinMix_add]

private theorem reachedPairOrderedRow_eq_daughters {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) (k : Shell 3) (s : Spins 3) :
    reachedPairOrderedRow S c cut D n v k s =
      orderedDaughters c cut D n (k 0,k 1)
        (fun a => S.wave 2 v ![k 0+k 1,k 2] ![a,sc])
        (fun a => S.wave 2 v ![k 2,k 0+k 1] ![a,sc]) s := by
  let u : Fibre := fun a => S.wave 2 v ![k 0+k 1,k 2] ![a,sc]
  let w : Fibre := fun a => S.wave 2 v ![k 2,k 0+k 1] ![a,sc]
  let z := (k 0,k 1)
  have hm : physicalMixedDaughterRow S c cut D n v k s =
      (2 * Real.sqrt 3 : ℂ) * mixedDaughters c cut D n z w s := by
    rcases h₀ : s 0 with ⟨i,j⟩ | ⟨⟩ <;> rcases h₁ : s 1 with ⟨l,m⟩ | ⟨⟩ <;>
      rcases h₂ : s 2 with ⟨a,b⟩ | ⟨⟩ <;>
      simp [physicalMixedDaughterRow, mixedDaughters, mixedFibre, tensorFibre, tensorEntries,
        z, w, sc, tt, h₀, h₁, h₂]
  have hs : physicalTensorScalarOrderedRow S c cut D n v k s =
      (2 * Real.sqrt 3 : ℂ) * (vertexGapWeight cut D n z * scalarDaughters c z u s) := by
    by_cases hs : s = scalarTripleSpin
    · simp only [physicalTensorScalarOrderedRow, scalarDaughters, hs, ite_true,
        vertexGapWeight, rareReturn_gapVertexCoefficient, Finset.mul_sum, mul_assoc, u, z]
    · simp only [physicalTensorScalarOrderedRow, scalarDaughters, hs, ite_false, mul_zero]
  have ht : physicalTensorTensorRow S c cut D n v k s =
      (2 * Real.sqrt 3 : ℂ) * (vertexGapWeight cut D n z * tensorDaughters c z u s) := by
    by_cases hs : s 2 = sc
    · simp only [physicalTensorTensorRow, tensorDaughters, hs, ite_true, screenedVertex_expand,
        physicalTensorTensorTerm, vertexGapWeight, rareReturn_gapVertexCoefficient, Finset.mul_sum,
        mul_assoc, u, z]
    · simp only [physicalTensorTensorRow, tensorDaughters, hs, ite_false, mul_zero]
  rw [reachedPairOrderedRow, hm, hs, ht]
  change _ = orderedDaughters c cut D n z u w s
  unfold orderedDaughters
  ring

open Set Filter MeasureTheory
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private carrierRotation_wave restFrame restRotation from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private rotation_zero_wave from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairUpSymmetry
open private ae_symmetrize_congr from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation

private theorem reachedPairOrderedRow_rotate {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (g : Rotation) (v : H.E) :
    let R := restRotation g
    reachedPairOrderedRow S c cut D n (wickVertexDyadic_physicalRotation S g v) =ᵐ[volume]
      (fun k => spinMix R (reachedPairOrderedRow S c cut D n v (vacancyShellIsometry R.symm 3 k))) := by
  intro R
  let V := wickVertexDyadic_physicalRotation S g
  have hw := carrierRotation_wave S g v 2
  filter_upwards [physicalTensorPair_qmp.ae hw, physicalMixedReplacedPair_qmp.ae hw,
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure Space3)) 0 0,
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure Space3)) 1 0] with k hT hM hx hy
  let q := vacancyShellIsometry R.symm 3 k
  have hp : vacancyShellIsometry R.symm 2 (![k 0+k 1,k 2] : Shell 2) =
      ![q 0+q 1,q 2] := by
    funext i
    fin_cases i
    · change R.symm (k 0+k 1) = R.symm (k 0) + R.symm (k 1)
      exact R.symm.map_add _ _
    · rfl
  have hr : vacancyShellIsometry R.symm 2 (![k 2,k 0+k 1] : Shell 2) =
      ![q 2,q 0+q 1] := by
    funext i
    fin_cases i
    · rfl
    · change R.symm (k 0+k 1) = R.symm (k 0) + R.symm (k 1)
      exact R.symm.map_add _ _
  let u : Fibre := fun a => S.wave 2 v ![q 0+q 1,q 2] ![a,sc]
  let w : Fibre := fun a => S.wave 2 v ![q 2,q 0+q 1] ![a,sc]
  have hu : (fun a => S.wave 2 (V v) ![k 0+k 1,k 2] ![a,sc]) = rotateFibre R u := by
    funext a
    change ∀ t, S.wave 2 (V v) ![k 0+k 1,k 2] t =
      spinMix R (S.wave 2 v (vacancyShellIsometry R.symm 2 ![k 0+k 1,k 2])) t at hT
    rw [hT, hp, spinMix_scalarLast_two]
  have hv : (fun a => S.wave 2 (V v) ![k 2,k 0+k 1] ![a,sc]) = rotateFibre R w := by
    funext a
    change ∀ t, S.wave 2 (V v) ![k 2,k 0+k 1] t =
      spinMix R (S.wave 2 v (vacancyShellIsometry R.symm 2 ![k 2,k 0+k 1])) t at hM
    rw [hM, hr, spinMix_scalarLast_two]
  have hq : (R (q 0),R (q 1)) = (k 0,k 1) :=
    Prod.ext (R.apply_symm_apply _) (R.apply_symm_apply _)
  have hqx : q 0 ≠ 0 := fun e => hx (R.symm.injective (e.trans (map_zero R.symm).symm))
  have hqy : q 1 ≠ 0 := fun e => hy (R.symm.injective (e.trans (map_zero R.symm).symm))
  funext s
  rw [reachedPairOrderedRow_eq_daughters, hu, hv, ← hq]
  have he := orderedDaughters_rotate (restFrame g) (wickVertexDyadic_restFrame_fixes_time g 1)
    c cut D n (q 0,q 1) hqx hqy u w s
  exact he.trans (congrArg (fun f => spinMix R f s) (funext fun t =>
    (reachedPairOrderedRow_eq_daughters S c cut D n v q t).symm))

private theorem spinMix_perm {m : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (u : Spins m → ℂ) (π : Equiv.Perm (Fin m)) (s : Spins m) :
    spinMix R u (s ∘ π) = spinMix R (fun t => u (t ∘ π)) s := by
  unfold spinMix
  rw [← Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl Component))]
  refine Finset.sum_congr rfl fun t _ => ?_
  change spinWeight R (s ∘ π) (t ∘ π) * u (t ∘ π) =
    spinWeight R s t * u (t ∘ π)
  rw [show spinWeight R (s ∘ π) (t ∘ π) = spinWeight R s t from
    Equiv.prod_comp π (fun i => spinEntry R (s i) (t i))]

private theorem symmetrize_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (f : Sector 3) :
    symmetrize (fun k => spinMix R (f (vacancyShellIsometry R.symm 3 k))) =
      (fun k => spinMix R (symmetrize f (vacancyShellIsometry R.symm 3 k))) := by
  funext k s
  let q := vacancyShellIsometry R.symm 3 k
  calc
    _ = (∑ π : Equiv.Perm (Fin 3), spinMix R (fun t => f (q ∘ π) (t ∘ π)) s) /
        (Nat.factorial 3 : ℂ) := by
      unfold symmetrize
      congr 1
      exact Finset.sum_congr rfl fun π _ => spinMix_perm R (f (q ∘ π)) π s
    _ = _ := by
      simp only [spinMix, symmetrize, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, q]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun π _ => by ring

/-- Proper-rotation covariance of the canonical upward singleton on the
original Fock carrier, including the full odd reached-pair sector. -/
theorem rareReturn_reachedPair_canonicalUp_rotate {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (g : Rotation) (v : H.E) :
    let T := rareReturn_ordered_physicalTwoThree S c cut D {n}
    let V := wickVertexDyadic_physicalRotation S g
    T (V v) = V (T v) := by
  intro T V
  let R := restRotation g
  obtain ⟨hL, hLzero⟩ := rareReturn_reachedPair_canonicalUp_wave S c cut D n (V v)
  obtain ⟨hR, hRzero⟩ := rareReturn_reachedPair_canonicalUp_wave S c cut D n v
  apply S.ext
  intro m
  by_cases hm : m = 3
  · subst m
    have h := hL.trans (ae_symmetrize_congr (reachedPairOrderedRow_rotate S c cut D n g v))
    rw [symmetrize_rotate] at h
    filter_upwards [h, carrierRotation_wave S g (T v) 3,
      (vacancyShellIsometry_measurePreserving R.symm 3).quasiMeasurePreserving.ae hR]
      with k hT hV hU
    exact hT.trans ((funext hV).trans (congrArg (spinMix R) hU)).symm
  · exact (hLzero m hm).trans (rotation_zero_wave S g (hRzero m hm)).symm

end QG.Scalar.Fields
