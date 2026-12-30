import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

/-! Volume V, `sp:V:det`. Cartesian polynomials for the canonical tensor rows. -/

noncomputable section

open Filter Matrix MeasureTheory MvPolynomial Set
open scoped Classical InnerProductSpace Matrix
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Scalar.Barriers QG.Scalar.Laboratory
open QG.Scalar.Evaporation.TerminalAngularTranslation

namespace QG.Scalar.Evaporation.TerminalTensorHarmonics

open private project_as_rank_one crossMatrix_mul_project from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private tensorScale tensorHarmonic_of_polar tensorHarmonic_of_rotated
  normal_dot_hessian_normal from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization

private abbrev PolynomialMatrix := Matrix Axis Axis CartesianPolynomial

private abbrev MatrixDegree (M : PolynomialMatrix) (d : ℕ) : Prop :=
  ∀ i j, (M i j).totalDegree ≤ d

private theorem matrixDegree_mul {M N : PolynomialMatrix} {b d : ℕ}
    (hM : MatrixDegree M b) (hN : MatrixDegree N d) : MatrixDegree (M * N) (b + d) := by
  intro i j
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hM i k) (hN k j))

private theorem matrixDegree_add {M N : PolynomialMatrix} {d : ℕ}
    (hM : MatrixDegree M d) (hN : MatrixDegree N d) : MatrixDegree (M + N) d := by
  intro i j
  exact (totalDegree_add _ _).trans (max_le (hM i j) (hN i j))

private theorem matrixDegree_smul {M : PolynomialMatrix} {P : CartesianPolynomial} {b d : ℕ}
    (hP : P.totalDegree ≤ b) (hM : MatrixDegree M d) : MatrixDegree (P • M) (b + d) := by
  intro i j
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hP (hM i j))

private def projectPolynomial : PolynomialMatrix :=
  Matrix.of fun i j => MvPolynomial.C (kr i j) - MvPolynomial.X i * MvPolynomial.X j

private def crossPolynomial : PolynomialMatrix :=
  !![0, -MvPolynomial.X 2, MvPolynomial.X 1;
    MvPolynomial.X 2, 0, -MvPolynomial.X 0;
    -MvPolynomial.X 1, MvPolynomial.X 0, 0]

private def hessianPolynomial (P : CartesianPolynomial) : PolynomialMatrix :=
  Matrix.of fun i j => pderiv j (pderiv i P)

private abbrev polynomialMode (i : ModeIndex) : CartesianPolynomial :=
  (normalizedHarmonicPolynomial i.degree i.component).val.val

private theorem polynomialMode_homogeneous (i : ModeIndex) :
    (polynomialMode i).IsHomogeneous i.degree :=
  (normalizedHarmonicPolynomial i.degree i.component).val.property

private def traceCorrection (i : ModeIndex) : CartesianPolynomial :=
  MvPolynomial.C (((i.degree - 1 : ℕ) : ℝ) * (i.degree : ℝ) / 2) * polynomialMode i

private def polarPolynomial (i : ModeIndex) : PolynomialMatrix :=
  projectPolynomial * hessianPolynomial (polynomialMode i) * projectPolynomial +
    traceCorrection i • projectPolynomial

private def oddPolynomial (i : ModeIndex) : PolynomialMatrix :=
  crossPolynomial * hessianPolynomial (polynomialMode i) * projectPolynomial +
    traceCorrection i • crossPolynomial

private theorem projectPolynomial_degree : MatrixDegree projectPolynomial 2 := by
  intro i j
  change (MvPolynomial.C (kr i j) - MvPolynomial.X i * MvPolynomial.X j).totalDegree ≤ 2
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_C, zero_max]
  exact (totalDegree_mul _ _).trans (by simp)

private theorem crossPolynomial_degree : MatrixDegree crossPolynomial 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [crossPolynomial, totalDegree_neg]

private theorem hessianPolynomial_degree (i : ModeIndex) :
    MatrixDegree (hessianPolynomial (polynomialMode i)) (i.degree - 2) := by
  intro a b
  have h := ((polynomialMode_homogeneous i).pderiv (i := a)).pderiv (i := b)
  simpa only [hessianPolynomial, Matrix.of_apply, Nat.sub_sub] using h.totalDegree_le

private theorem traceCorrection_degree (i : ModeIndex) : (traceCorrection i).totalDegree ≤ i.degree := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (polynomialMode_homogeneous i).totalDegree_le

private theorem polarPolynomial_degree (i : ModeIndex) (hi : i.type ≠ .scalar) :
    MatrixDegree (polarPolynomial i) (i.degree + 2) := by
  have h : 2 + (i.degree - 2) + 2 = i.degree + 2 := by have := i.high hi; omega
  apply matrixDegree_add
  · rw [← h]
    exact matrixDegree_mul (matrixDegree_mul projectPolynomial_degree (hessianPolynomial_degree i))
      projectPolynomial_degree
  · exact matrixDegree_smul (traceCorrection_degree i) projectPolynomial_degree

private theorem oddPolynomial_degree (i : ModeIndex) (hi : i.type ≠ .scalar) :
    MatrixDegree (oddPolynomial i) (i.degree + 1) := by
  have h : 1 + (i.degree - 2) + 2 = i.degree + 1 := by have := i.high hi; omega
  apply matrixDegree_add
  · rw [← h]
    exact matrixDegree_mul (matrixDegree_mul crossPolynomial_degree (hessianPolynomial_degree i))
      projectPolynomial_degree
  · exact matrixDegree_smul (traceCorrection_degree i) crossPolynomial_degree

private abbrev coordinateEval (n : Angle) : CartesianPolynomial →+* ℝ :=
  MvPolynomial.eval (fun i => n.val i)

private theorem eval_projectPolynomial (n : Angle) :
    (coordinateEval n).mapMatrix projectPolynomial = Project n.val := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  ext i j
  change coordinateEval n (MvPolynomial.C (kr i j) - MvPolynomial.X i * MvPolynomial.X j) =
    kr i j - n.val i * n.val j / ‖n.val‖ ^ 2
  simp [coordinateEval, hn]

private theorem eval_crossPolynomial (n : Angle) :
    (coordinateEval n).mapMatrix crossPolynomial = crossMatrix n.val := by
  ext i j
  change coordinateEval n (crossPolynomial i j) = crossMatrix n.val i j
  fin_cases i <;> fin_cases j <;> simp [crossPolynomial, crossMatrix, coordinateEval]

private theorem eval_hessianPolynomial (i : ModeIndex) (n : Angle) :
    (coordinateEval n).mapMatrix (hessianPolynomial (polynomialMode i)) =
      cartesianHessian (modes.atMode i) n.val := by
  ext a b
  change polynomialFunction (pderiv b (pderiv a (polynomialMode i))) n.val =
    partialD (partialD (modes.Y i.degree i.component) a) b n.val
  rw [modes_polynomial, partialD_polynomialFunction, partialD_polynomialFunction]

/-- On the unit sphere the trace correction is the Euler contraction of
the Hessian. The two radial contractions contribute degrees `l-1` and `l`. -/
private theorem eval_traceCorrection (i : ModeIndex) (hi : i.type ≠ .scalar) (n : Angle) :
    coordinateEval n (traceCorrection i) =
      -((Project n.val * cartesianHessian (modes.atMode i) n.val).trace / 2) := by
  let A := cartesianHessian (modes.atMode i) n.val
  let v : Axis → ℝ := fun j => n.val j
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have htrace : A.trace = 0 := cartesianHessian_trace (modes.harmonic i.degree i.component) _
  have hRank : (vecMulVec v v * A).trace = v ⬝ᵥ (A *ᵥ v) := by
    simp [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]
  have hil : i.degree - 2 + 2 = i.degree := by have := i.high hi; omega
  have hHom (a : ℝ) (x : Space3) :
      modes.atMode i (a • x) = a ^ (i.degree - 2 + 2) * modes.atMode i x := by
    rw [hil]
    exact modes.homogeneous i.degree i.component a x
  have hEuler : v ⬝ᵥ (A *ᵥ v) =
      (((i.degree - 2 : ℕ) : ℝ) + 1) * (((i.degree - 2 : ℕ) : ℝ) + 2) *
        modes.atMode i n.val :=
    normal_dot_hessian_normal (modes.smooth i.degree i.component 2) hHom n.val
  unfold traceCorrection
  rw [show (i.degree - 1 : ℕ) = i.degree - 2 + 1 by have := i.high hi; omega]
  change coordinateEval n
    (MvPolynomial.C (((i.degree - 2 + 1 : ℕ) : ℝ) * (i.degree : ℝ) / 2) * polynomialMode i) =
    -((Project n.val * A).trace / 2)
  rw [project_as_rank_one n.val hn, sub_mul, one_mul, trace_sub, htrace, hRank]
  rw [hEuler]
  simp only [map_mul, coordinateEval, eval_C, Nat.cast_add, Nat.cast_one]
  have hcast : (i.degree : ℝ) = ((i.degree - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hil.symm
  rw [hcast]
  change _ * modes.atMode i n.val = _
  ring

private theorem eval_polarPolynomial (i : ModeIndex) (hi : i.type ≠ .scalar) (n : Angle) :
    (coordinateEval n).mapMatrix (polarPolynomial i) = sphereHess (modes.atMode i) n.val := by
  ext a b
  change coordinateEval n ((polarPolynomial i) a b) = sphereHess (modes.atMode i) n.val a b
  have hP (a b : Axis) : coordinateEval n (projectPolynomial a b) = Project n.val a b :=
    congrArg (fun M : Mat3 => M a b) (eval_projectPolynomial n)
  have hA (a b : Axis) : coordinateEval n ((hessianPolynomial (polynomialMode i)) a b) =
      cartesianHessian (modes.atMode i) n.val a b :=
    congrArg (fun M : Mat3 => M a b) (eval_hessianPolynomial i n)
  change _ = TTproject n.val (cartesianHessian (modes.atMode i) n.val) a b
  simp only [polarPolynomial, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    Matrix.mul_apply, map_sum, map_mul, hP, hA, eval_traceCorrection i hi n, TTproject,
    Matrix.sub_apply, neg_mul]
  ring

private theorem eval_oddPolynomial (i : ModeIndex) (hi : i.type ≠ .scalar) (n : Angle) :
    (coordinateEval n).mapMatrix (oddPolynomial i) =
      crossMatrix n.val * sphereHess (modes.atMode i) n.val := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  let J := crossMatrix n.val
  let A := cartesianHessian (modes.atMode i) n.val
  have he : J * sphereHess (modes.atMode i) n.val =
      J * A * Project n.val - ((Project n.val * A).trace / 2) • J := by
    change J * TTproject n.val A = _
    simp only [TTproject, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc]
    rw [crossMatrix_mul_project n.val hn]
  rw [he]
  ext a b
  change coordinateEval n ((oddPolynomial i) a b) = _
  have hP (a b : Axis) : coordinateEval n (projectPolynomial a b) = Project n.val a b :=
    congrArg (fun M : Mat3 => M a b) (eval_projectPolynomial n)
  have hA (a b : Axis) : coordinateEval n ((hessianPolynomial (polynomialMode i)) a b) = A a b :=
    congrArg (fun M : Mat3 => M a b) (eval_hessianPolynomial i n)
  have hJ (a b : Axis) : coordinateEval n (crossPolynomial a b) = J a b :=
    congrArg (fun M : Mat3 => M a b) (eval_crossPolynomial n)
  simp only [oddPolynomial, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    Matrix.mul_apply, map_sum, map_mul, hP, hA, hJ, eval_traceCorrection i hi n,
    Matrix.sub_apply, neg_mul]
  rfl

/-- The canonical polar Cartesian components have degree at most `l+2`.
The canonical odd components have the sharper degree at most `l+1`
because the cross matrix kills the left normal projection. -/
theorem tensorHarmonic_cartesian_polynomial (i : ModeIndex) (hi : i.type ≠ .scalar)
    (a b : Axis) :
    ∃ P : CartesianPolynomial, P.totalDegree ≤ i.degree + (if i.type = .polar then 2 else 1) ∧
      ∀ n : Angle, tensorHarmonic modes i n.val a b = restrictSpherePolynomial P n := by
  by_cases hp : i.type = .polar
  · refine ⟨MvPolynomial.C (tensorScale i) * polarPolynomial i a b, ?_, ?_⟩
    · simp only [hp, ite_true]
      exact (totalDegree_mul _ _).trans (by simpa using polarPolynomial_degree i hi a b)
    · intro n
      rw [tensorHarmonic_of_polar modes i hp n]
      change _ = coordinateEval n (MvPolynomial.C (tensorScale i) * polarPolynomial i a b)
      rw [map_mul, eval_C]
      exact congrArg (fun z : ℝ => tensorScale i * z)
        (congrArg (fun M : Mat3 => M a b) (eval_polarPolynomial i hi n)).symm
  · refine ⟨MvPolynomial.C (tensorScale i) * oddPolynomial i a b, ?_, ?_⟩
    · simp only [hp, ite_false]
      exact (totalDegree_mul _ _).trans (by simpa using oddPolynomial_degree i hi a b)
    · intro n
      rw [tensorHarmonic_of_rotated modes i hp n]
      change _ = coordinateEval n (MvPolynomial.C (tensorScale i) * oddPolynomial i a b)
      rw [map_mul, eval_C]
      exact congrArg (fun z : ℝ => tensorScale i * z)
        (congrArg (fun M : Mat3 => M a b) (eval_oddPolynomial i hi n)).symm

/-- The component-polynomial supplier for the terminal translation. -/
theorem tensorFiber_cartesian_polynomial (i : ModeIndex) (hi : i.type ≠ .scalar)
    (a : Component) :
    ∃ P : CartesianPolynomial, P.totalDegree ≤ i.degree + 2 ∧
      ∀ n : Angle, angularFiber modes i n.val a = restrictSpherePolynomial P n := by
  rcases a with ⟨a, b⟩ | ⟨⟩
  · obtain ⟨P, hP, he⟩ := tensorHarmonic_cartesian_polynomial i hi a b
    refine ⟨P, hP.trans (Nat.add_le_add_left ?_ _), ?_⟩
    · split <;> omega
    · simpa only [angularFiber, hi, ite_false, Sum.elim_inl] using he
  · refine ⟨0, by simp, ?_⟩
    intro n
    simp [angularFiber, hi]

/-- Only the odd/polar angular span identification remains in the
tensor translation cutoff. -/
theorem phaseTaylor_mul_canonical_tensor_mem (hTT : TTSpanIdentification)
    {R h : ℝ} (hR : 0 ≤ R) (X : Space3) (i : ModeIndex) (hi : i.type ≠ .scalar)
    (hb : i.degree + 2 + 2 ≤ taylorDegree R) :
    (fun n a => phaseTaylor (taylorDegree R) (translationArgument X h n) *
      (angularFiber modes i n.val a : ℂ)) ∈ tensorCutSpan (angularCut R) :=
  phaseTaylor_mul_tensor_mem hTT hR X i hi hb (tensorFiber_cartesian_polynomial i hi)

private theorem polynomial_pderiv_comm (P : CartesianPolynomial) (a b : Axis) :
    pderiv a (pderiv b P) = pderiv b (pderiv a P) := by
  apply polynomialFunction_injective
  simp only [← partialD_polynomialFunction]
  exact QG.Geometry.partialD_comm (polynomialFunction_contDiff P 2) b a

private theorem laplacian_pderiv (P : CartesianPolynomial) (a : Axis) :
    polynomialLaplacian (pderiv a P) = pderiv a (polynomialLaplacian P) := by
  simp only [polynomialLaplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    rw [polynomial_pderiv_comm P k a, polynomial_pderiv_comm (pderiv k P) k a]

private theorem laplacian_polynomialMode (i : ModeIndex) :
    polynomialLaplacian (polynomialMode i) = 0 := by
  apply polynomialFunction_injective
  rw [← grad2_polynomialFunction, polynomialFunction_zero, ← modes_polynomial]
  exact modes.harmonic _ _

private theorem laplacian_hessianPolynomial (i : ModeIndex) (a b : Axis) :
    polynomialLaplacian (hessianPolynomial (polynomialMode i) a b) = 0 := by
  change polynomialLaplacian (pderiv b (pderiv a (polynomialMode i))) = 0
  rw [laplacian_pderiv, laplacian_pderiv, laplacian_polynomialMode, map_zero, map_zero]

private theorem laplacian_X_mul (a : Axis) (P : CartesianPolynomial) :
    polynomialLaplacian (MvPolynomial.X a * P) =
      MvPolynomial.X a * polynomialLaplacian P + 2 * pderiv a P := by
  have h (b : Axis) :
      pderiv b (pderiv b (MvPolynomial.X a * P)) =
        MvPolynomial.X a * pderiv b (pderiv b P) + if b = a then 2 * pderiv a P else 0 := by
    by_cases hba : b = a
    · subst b
      simp
      ring
    · simp [hba, Ne.symm hba]
  simp only [polynomialLaplacian_apply, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp

private theorem crossPolynomial_homogeneous (a b : Axis) :
    (crossPolynomial a b).IsHomogeneous 1 := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact isHomogeneous_zero (σ := Axis) (R := ℝ) 1
    | exact isHomogeneous_X (R := ℝ) _
    | exact (isHomogeneous_X (R := ℝ) _).neg

private theorem rotatedHessianPolynomial_homogeneous (i : ModeIndex) (a b : Axis) :
    ((crossPolynomial * hessianPolynomial (polynomialMode i)) a b).IsHomogeneous (1 + (i.degree - 2)) := by
  rw [Matrix.mul_apply]
  apply IsHomogeneous.sum
  intro c _
  have h := ((polynomialMode_homogeneous i).pderiv (i := c)).pderiv (i := b)
  exact (crossPolynomial_homogeneous a c).mul (by simpa only [Nat.sub_sub, hessianPolynomial, Matrix.of_apply] using h)

private theorem laplacian_rotatedHessianPolynomial (i : ModeIndex) (a b : Axis) :
    polynomialLaplacian ((crossPolynomial * hessianPolynomial (polynomialMode i)) a b) = 0 := by
  let H := hessianPolynomial (polynomialMode i)
  have hThird (j k : Axis) : pderiv j (H k b) = pderiv k (H j b) := by
    change pderiv j (pderiv b (pderiv k (polynomialMode i))) =
      pderiv k (pderiv b (pderiv j (polynomialMode i)))
    calc
      _ = pderiv b (pderiv j (pderiv k (polynomialMode i))) :=
        polynomial_pderiv_comm _ _ _
      _ = pderiv b (pderiv k (pderiv j (polynomialMode i))) := by
        rw [polynomial_pderiv_comm (polynomialMode i) j k]
      _ = _ := polynomial_pderiv_comm _ _ _
  have hH (a b : Axis) : polynomialLaplacian (H a b) = 0 :=
    laplacian_hessianPolynomial i a b
  change polynomialLaplacian ((crossPolynomial * H) a b) = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;>
    simp [crossPolynomial, neg_mul, laplacian_X_mul, hH] <;>
    first
    | rw [hThird 2 1]; ring
    | rw [hThird 0 2]; ring
    | rw [hThird 1 0]; ring

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private theorem continuous_polynomial_cast (P : CartesianPolynomial) :
    Continuous (fun n : Angle => (restrictSpherePolynomial P n : ℂ)) :=
  Complex.continuous_ofReal.comp (restrictSpherePolynomial P).continuous

private theorem scalarCut_orthogonal_polynomial {m k : ℕ} (hm : m < k) {f : Angle → ℂ}
    (hf : f ∈ scalarCutSpan m) (P : CartesianPolynomial) (hP : P.IsHomogeneous k)
    (hH : polynomialLaplacian P = 0) :
    Continuous f ∧ (∫ n : Angle, f n * (restrictSpherePolynomial P n : ℂ) ∂solid) = 0 := by
  have hQ := continuous_polynomial_cast P
  unfold scalarCutSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    refine ⟨Complex.continuous_ofReal.comp (solidHarmonic j.val).continuous, ?_⟩
    simp_rw [solidHarmonic_apply, ← Complex.ofReal_mul, integral_complex_ofReal]
    change ((∫ n : Angle, modes.Y j.val.1 j.val.2 n.val * polynomialFunction P n.val ∂solid : ℝ) : ℂ) = 0
    rw [solid_orthogonal (modes.smooth _ _ 2) (polynomialFunction_contDiff P 2)
      (modes.harmonic _ _) (by rw [grad2_polynomialFunction, hH, polynomialFunction_zero])
      (modes.homogeneous _ _) (polynomialFunction_homogeneous hP) (by have := j.property; omega),
      Complex.ofReal_zero]
  | zero => exact ⟨continuous_const, by simp⟩
  | add a b ha hb iha ihb =>
    refine ⟨iha.1.add ihb.1, ?_⟩
    simp only [Pi.add_apply, add_mul]
    have ha' : Integrable (fun n => a n * (restrictSpherePolynomial P n : ℂ)) solid :=
      (iha.1.mul hQ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hb' : Integrable (fun n => b n * (restrictSpherePolynomial P n : ℂ)) solid :=
      (ihb.1.mul hQ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add ha' hb', iha.2, ihb.2, add_zero]
  | smul c f hf ih =>
    refine ⟨continuous_const.smul ih.1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, ih.2, mul_zero]

private abbrev ComplexMatrix := Matrix Axis Axis ℂ

private def screenMatrix (u : Fibre) : ComplexMatrix := Matrix.of fun a b => u (tt a b)

private abbrev castMatrix : Mat3 →+* ComplexMatrix := Complex.ofRealHom.mapMatrix

private theorem castMatrix_smul (c : ℝ) (A : Mat3) :
    castMatrix (c • A) = (c : ℂ) • castMatrix A := by
  ext a b
  change ((c * A a b : ℝ) : ℂ) = (c : ℂ) * (A a b : ℂ)
  exact Complex.ofReal_mul c (A a b)

private theorem screenMatrix_symm {n : Space3} {u : Fibre} (hu : Screen n u) :
    (screenMatrix u)ᵀ = screenMatrix u := by
  ext a b
  exact hu.1 b a

private theorem screenMatrix_trace {n : Space3} {u : Fibre} (hu : Screen n u) :
    (screenMatrix u).trace = 0 := hu.2.1

private theorem screenMatrix_mul_project {n : Space3} (hn : ‖n‖ = 1)
    {u : Fibre} (hu : Screen n u) :
    screenMatrix u * castMatrix (Project n) = screenMatrix u ∧
      castMatrix (Project n) * screenMatrix u = screenMatrix u := by
  let v : Axis → ℂ := fun i => (n i : ℂ)
  let U := screenMatrix u
  have hLeft : v ᵥ* U = 0 := funext hu.2.2
  have hRight : U *ᵥ v = 0 := by
    rw [← Matrix.vecMul_transpose, screenMatrix_symm hu]
    exact hLeft
  have hProject : castMatrix (Project n) = 1 - vecMulVec v v := by
    rw [project_as_rank_one n hn, map_sub, map_one]
    ext a b
    simp [v, vecMulVec_apply]
  rw [hProject]
  constructor
  · rw [mul_sub, mul_one, mul_vecMulVec, hRight]
    simp
  · rw [sub_mul, one_mul, vecMulVec_mul, hLeft]
    simp

private theorem screenMatrix_trace_cross {n : Space3} {u : Fibre} (hu : Screen n u) :
    (screenMatrix u * castMatrix (crossMatrix n)).trace = 0 := by
  have hJ : (castMatrix (crossMatrix n))ᵀ = -castMatrix (crossMatrix n) := by
    ext a b
    change (crossMatrix n b a : ℂ) = -(crossMatrix n a b : ℂ)
    have he := congrArg (fun M : Mat3 => M a b) (crossMatrix_transpose n)
    change crossMatrix n b a = -crossMatrix n a b at he
    exact_mod_cast he
  have h := Matrix.trace_transpose (screenMatrix u * castMatrix (crossMatrix n))
  rw [transpose_mul, hJ, screenMatrix_symm hu, neg_mul, trace_neg, trace_mul_comm] at h
  linear_combination (-(1 / 2 : ℂ)) * h

private theorem screened_trace_ttproject {n : Space3} (hn : ‖n‖ = 1)
    {u : Fibre} (hu : Screen n u) (A : Mat3) :
    (screenMatrix u * castMatrix (TTproject n A)).trace =
      (screenMatrix u * castMatrix A).trace := by
  let U := screenMatrix u
  let P := castMatrix (Project n)
  let B := castMatrix A
  obtain ⟨hUP, hPU⟩ := screenMatrix_mul_project hn hu
  have htrace : (U * P).trace = 0 := by rw [hUP, screenMatrix_trace hu]
  have hp : (U * (P * B * P)).trace = (U * B).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUP, trace_mul_comm (U * B) P,
      ← Matrix.mul_assoc, hPU]
  change (U * castMatrix (Project n * A * Project n -
    ((Project n * A).trace / 2) • Project n)).trace = _
  rw [map_sub, map_mul, map_mul, castMatrix_smul, mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    hp, htrace]
  simp only [smul_zero, sub_zero]
  rfl

private theorem screened_trace_cross_ttproject {n : Space3} (hn : ‖n‖ = 1)
    {u : Fibre} (hu : Screen n u) (A : Mat3) :
    (screenMatrix u * castMatrix (crossMatrix n * TTproject n A)).trace =
      (screenMatrix u * castMatrix (crossMatrix n * A)).trace := by
  let U := screenMatrix u
  let P := castMatrix (Project n)
  let J := castMatrix (crossMatrix n)
  let B := castMatrix A
  obtain ⟨_, hPU⟩ := screenMatrix_mul_project hn hu
  have hcross : crossMatrix n * TTproject n A =
      crossMatrix n * A * Project n - ((Project n * A).trace / 2) • crossMatrix n := by
    simp only [TTproject, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc]
    rw [crossMatrix_mul_project n hn]
  have hp : (U * (J * B * P)).trace = (U * (J * B)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (U * (J * B)) P, ← Matrix.mul_assoc, hPU]
  rw [hcross, map_sub, map_mul, map_mul, castMatrix_smul, mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    hp, screenMatrix_trace_cross hu]
  simp [U, J, B]

private theorem screened_trace_sum {n : Space3} {u : Fibre} (hu : Screen n u) (A : Mat3) :
    (screenMatrix u * castMatrix A).trace = ∑ a : Axis, ∑ b : Axis, u (tt a b) * (A a b : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    change u (tt b a) * (A a b : ℂ) = _
    rw [hu.1 b a]

/-- The integral against a canonical odd or polar angular row. -/
def tensorCoefficient (u : Angle → Fibre) (i : ModeIndex) : ℂ :=
  ∫ n : Angle, ∑ a : Component, u n a * (angularFiber modes i n.val a : ℂ) ∂solid

private theorem tensorCoefficient_polar_integrand {i : ModeIndex} (hi : i.type = .polar)
    {u : Fibre} (n : Angle) (hu : Screen n.val u) :
    (∑ a : Component, u a * (angularFiber modes i n.val a : ℂ)) =
      (tensorScale i : ℂ) *
        ∑ a : Axis, ∑ b : Axis, u (tt a b) * (cartesianHessian (modes.atMode i) n.val a b : ℂ) := by
  let A := cartesianHessian (modes.atMode i) n.val
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hs : i.type ≠ .scalar := by rw [hi]; decide
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, angularFiber, hs, ite_false, Sum.elim_inl,
    Sum.elim_inr, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [tensorHarmonic_of_polar modes i hi n, ← screened_trace_sum hu A,
    ← screened_trace_ttproject hn hu A, screened_trace_sum hu (TTproject n.val A)]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    change u (tt a b) * ((tensorScale i : ℂ) * (TTproject n.val A a b : ℂ)) = _
    rw [mul_left_comm]

private theorem tensorCoefficient_odd_integrand {i : ModeIndex} (hi : i.type ≠ .scalar)
    (hp : i.type ≠ .polar) {u : Fibre} (n : Angle) (hu : Screen n.val u) :
    (∑ a : Component, u a * (angularFiber modes i n.val a : ℂ)) =
      (tensorScale i : ℂ) * ∑ a : Axis, ∑ b : Axis,
        u (tt a b) * ((crossMatrix n.val * cartesianHessian (modes.atMode i) n.val) a b : ℂ) := by
  let A := cartesianHessian (modes.atMode i) n.val
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, angularFiber, hi, ite_false, Sum.elim_inl,
    Sum.elim_inr, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [tensorHarmonic_of_rotated modes i hp n, ← screened_trace_sum hu (crossMatrix n.val * A),
    ← screened_trace_cross_ttproject hn hu A,
    screened_trace_sum hu (crossMatrix n.val * TTproject n.val A)]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    change u (tt a b) * ((tensorScale i : ℂ) * ((crossMatrix n.val * TTproject n.val A) a b : ℂ)) = _
    rw [mul_left_comm]

/-- High canonical tensor coefficients vanish on screened inputs whose
Cartesian components lie in the stated scalar cutoff. -/
theorem tensorCoefficient_eq_zero_above_cutoff {m : ℕ} {u : Angle → Fibre}
    (hu : ∀ n, Screen n.val (u n))
    (hc : ∀ a : Component, (fun n => u n a) ∈ scalarCutSpan m)
    (i : ModeIndex) (hi : i.type ≠ .scalar)
    (hd : m + (if i.type = .polar then 2 else 1) < i.degree) :
    tensorCoefficient u i = 0 := by
  have hIntegral (P : PolynomialMatrix) (k : ℕ) (hk : m < k)
      (hHom : ∀ a b, (P a b).IsHomogeneous k) (hLap : ∀ a b, polynomialLaplacian (P a b) = 0) :
      (∫ n : Angle, ∑ a : Axis, ∑ b : Axis, u n (tt a b) *
        (restrictSpherePolynomial (P a b) n : ℂ) ∂solid) = 0 := by
    have hf (a b : Axis) := scalarCut_orthogonal_polynomial hk (hc (tt a b)) (P a b) (hHom a b) (hLap a b)
    have hI (a b : Axis) : Integrable (fun n => u n (tt a b) *
        (restrictSpherePolynomial (P a b) n : ℂ)) solid :=
      ((hf a b).1.mul (continuous_polynomial_cast (P a b))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hIs (a : Axis) : Integrable (fun n => ∑ b : Axis, u n (tt a b) *
        (restrictSpherePolynomial (P a b) n : ℂ)) solid :=
      integrable_finsetSum _ (fun b _ => hI a b)
    rw [integral_finsetSum _ (fun a _ => hIs a)]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ => hI a b)]
    exact Finset.sum_eq_zero fun b _ => (hf a b).2
  by_cases hp : i.type = .polar
  · have hDeg : m < i.degree - 2 := by simp only [hp, ite_true] at hd; omega
    have hEq (n : Angle) (a b : Axis) :
        restrictSpherePolynomial (hessianPolynomial (polynomialMode i) a b) n =
          cartesianHessian (modes.atMode i) n.val a b :=
      congrArg (fun M : Mat3 => M a b) (eval_hessianPolynomial i n)
    unfold tensorCoefficient
    simp_rw [fun n => tensorCoefficient_polar_integrand hp n (hu n), ← hEq]
    rw [integral_const_mul, hIntegral _ _ hDeg _ (laplacian_hessianPolynomial i), mul_zero]
    intro a b
    simpa only [hessianPolynomial, Matrix.of_apply, Nat.sub_sub] using
      ((polynomialMode_homogeneous i).pderiv (i := a)).pderiv (i := b)
  · have hDeg : m < 1 + (i.degree - 2) := by simp only [hp, ite_false] at hd; have := i.high hi; omega
    have hEq (n : Angle) (a b : Axis) :
        restrictSpherePolynomial ((crossPolynomial * hessianPolynomial (polynomialMode i)) a b) n =
          (crossMatrix n.val * cartesianHessian (modes.atMode i) n.val) a b := by
      have h := congrArg (fun M : Mat3 => M a b) (show
        (coordinateEval n).mapMatrix (crossPolynomial * hessianPolynomial (polynomialMode i)) =
          crossMatrix n.val * cartesianHessian (modes.atMode i) n.val by
            rw [map_mul, eval_crossPolynomial, eval_hessianPolynomial])
      exact h
    unfold tensorCoefficient
    simp_rw [fun n => tensorCoefficient_odd_integrand hi hp n (hu n), ← hEq]
    rw [integral_const_mul, hIntegral _ _ hDeg (rotatedHessianPolynomial_homogeneous i)
      (laplacian_rotatedHessianPolynomial i), mul_zero]

/-- The remaining completeness input. It asks that the canonical
odd/polar rows separate continuous, pointwise screened tensor fields,
without imposing a scalar or tensor degree cutoff. -/
def TTAngularSeparation : Prop :=
  ∀ u : Angle → Fibre,
    (∀ a : Component, Continuous (fun n => u n a)) →
    (∀ n, u n sc = 0 ∧ Screen n.val (u n)) →
    (∀ i : ModeIndex, i.type ≠ .scalar → tensorCoefficient u i = 0) →
    u = 0

private def canonicalTensorRow (i : ModeIndex) : Angle → Fibre :=
  fun n a => (angularFiber modes i n.val a : ℂ)

private theorem continuous_canonicalTensorRow (i : ModeIndex) (a : Component) :
    Continuous (fun n => canonicalTensorRow i n a) := by
  apply Complex.continuous_ofReal.comp
  apply (angularFiber_continuousOn modes i a).comp_continuous continuous_subtype_val
  intro n
  exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num)

private theorem tensorCoefficient_integrable {u : Angle → Fibre}
    (hu : ∀ a : Component, Continuous (fun n => u n a)) (i : ModeIndex) :
    Integrable (fun n : Angle => ∑ a : Component, u n a * canonicalTensorRow i n a) solid := by
  apply integrable_finsetSum
  intro a _
  exact ((hu a).mul (continuous_canonicalTensorRow i a)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem tensorCoefficient_smul (c : ℂ) (u : Angle → Fibre) (i : ModeIndex) :
    tensorCoefficient (c • u) i = c * tensorCoefficient u i := by
  simp only [tensorCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    integral_const_mul]

private theorem tensorCoefficient_add {u v : Angle → Fibre}
    (hu : ∀ a : Component, Continuous (fun n => u n a))
    (hv : ∀ a : Component, Continuous (fun n => v n a)) (i : ModeIndex) :
    tensorCoefficient (u + v) i = tensorCoefficient u i + tensorCoefficient v i := by
  simp only [tensorCoefficient, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact integral_add (tensorCoefficient_integrable hu i) (tensorCoefficient_integrable hv i)

private theorem tensorCoefficient_finsetSum {ι : Type*} (s : Finset ι) (u : ι → Angle → Fibre)
    (hu : ∀ j ∈ s, ∀ a : Component, Continuous (fun n => u j n a)) (i : ModeIndex) :
    tensorCoefficient (∑ j ∈ s, u j) i = ∑ j ∈ s, tensorCoefficient (u j) i := by
  unfold tensorCoefficient
  simp only [Finset.sum_apply, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Component))]
  exact integral_finsetSum _ (fun j hj => tensorCoefficient_integrable (hu j hj) i)

private theorem tensorCoefficient_row (i j : ModeIndex) :
    tensorCoefficient (canonicalTensorRow i) j = if i = j then 1 else 0 := by
  simp_rw [tensorCoefficient, canonicalTensorRow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    integral_complex_ofReal, angularFiber_inner]
  split <;> simp

open private modeIndex_eq_iff from QG.Scalar.BlackHoles.Evaporation.Observations.EarGram
open private canonical_tensor_screen from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

private abbrev TensorCutIndex (L : ℕ) := {i : ModeIndex // i.type ≠ .scalar ∧ i.degree ≤ L}

private instance (L : ℕ) : Finite (TensorCutIndex L) := by
  let f (i : TensorCutIndex L) : Bool × Fin (L + 1) × Fin (2 * L + 1) :=
    (decide (i.val.type = .polar), ⟨i.val.degree, by have := i.property.2; omega⟩,
      ⟨i.val.component.val, by
        have := i.val.component.isLt
        have := i.property.2
        omega⟩)
  apply Finite.of_injective f
  intro i j h
  apply Subtype.ext
  rw [modeIndex_eq_iff]
  have ht := congrArg Prod.fst h
  have hi := i.property.1
  have hj := j.property.1
  have hs : i.val.type = j.val.type := by
    cases hi' : i.val.type <;> cases hj' : j.val.type <;> simp_all [f]
  exact ⟨hs, congrArg (fun e => e.2.1.val) h, congrArg (fun e => e.2.2.val) h⟩

/-- The terminal finite angular span follows from continuous TT
coefficient separation. High modes are eliminated using their exact
Cartesian harmonic degrees before applying this input. -/
theorem TTSpanIdentification_of_separation (hsep : TTAngularSeparation) :
    TTSpanIdentification := by
  intro m u hs hc
  let L := m + 2
  let I := TensorCutIndex L
  let : Fintype I := Fintype.ofFinite I
  let z (j : I) : Angle → Fibre := tensorCoefficient u j.val • canonicalTensorRow j.val
  let v : Angle → Fibre := ∑ j : I, z j
  have hU (a : Component) : Continuous (fun n => u n a) :=
    (scalarCut_orthogonal_polynomial (k := m + 1) (by omega) (hc a) 0
      (isHomogeneous_zero (σ := Axis) (R := ℝ) _) (map_zero _)).1
  have hZ (j : I) (a : Component) : Continuous (fun n => z j n a) :=
    continuous_const.mul (continuous_canonicalTensorRow j.val a)
  have hV (a : Component) : Continuous (fun n => v n a) := by
    simp only [v, Finset.sum_apply]
    exact continuous_finsetSum _ fun j _ => hZ j a
  have hVscreen (n : Angle) (s : Finset I) :
      (∑ j ∈ s, z j) n sc = 0 ∧ Screen n.val ((∑ j ∈ s, z j) n) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simpa using QG.Boson.screen_zero n.val⟩
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj, Pi.add_apply]
      refine ⟨?_, QG.Boson.screen_add (QG.Boson.screen_smul _
        (canonical_tensor_screen j.val j.property.1 n)) ih.2⟩
      rw [ih.1, add_zero]
      simp [z, canonicalTensorRow, angularFiber, j.property.1, sc]
  have hv (n : Angle) : v n sc = 0 ∧ Screen n.val (v n) := hVscreen n Finset.univ
  have hC (i : ModeIndex) (hi : i.type ≠ .scalar) :
      tensorCoefficient v i = tensorCoefficient u i := by
    rw [show v = ∑ j : I, z j from rfl,
      tensorCoefficient_finsetSum _ _ (fun j _ => hZ j)]
    simp only [z, tensorCoefficient_smul, tensorCoefficient_row]
    by_cases hb : i.degree ≤ L
    · let j : I := ⟨i, hi, hb⟩
      rw [Finset.sum_eq_single (a := j)]
      · simp [j]
      · intro k _ hk
        simp [show k.val ≠ i from fun h => hk (Subtype.ext h)]
      · simp
    · have hz : tensorCoefficient u i = 0 :=
        tensorCoefficient_eq_zero_above_cutoff (fun n => (hs n).2) hc i hi (by
          dsimp [L] at hb
          split <;> omega)
      rw [hz]
      apply Finset.sum_eq_zero
      intro j _
      have hne : j.val ≠ i := fun he => hb (he ▸ j.property.2)
      simp [hne]
  have hW : u - v = 0 := by
    apply hsep
    · intro a
      exact (hU a).sub (hV a)
    · intro n
      refine ⟨by simp [(hs n).1, (hv n).1], ?_⟩
      change Screen n.val (u n - v n)
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (v n)]
      exact QG.Boson.screen_add (hs n).2 (QG.Boson.screen_smul _ (hv n).2)
    · intro i hi
      have hneg (a : Component) : Continuous (fun n => ((-1 : ℂ) • v) n a) :=
        continuous_const.mul (hV a)
      rw [sub_eq_add_neg, ← neg_one_smul ℂ v, tensorCoefficient_add hU hneg,
        tensorCoefficient_smul, hC i hi]
      ring
  rw [sub_eq_zero.mp hW]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end QG.Scalar.Evaporation.TerminalTensorHarmonics
