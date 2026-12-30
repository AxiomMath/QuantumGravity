import QG.Scalar.Scattering.Trees.Vertices.WardEuler

/-! The differential-ring Euler expressions are the existing finite evaluator. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering.WardJet
open ScalarModel WardFrame

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem matrixOfCoefficients_atSlot (g : Tensor (WardJet ι)) :
    matrixOfCoefficients (fun A => matrixAtSlot A g) = g := rfl

omit [DecidableEq ι] in
theorem matrixAtSlot_add (A : Finset ι) (g h : Tensor (WardJet ι)) :
    matrixAtSlot A (g + h) = matrixAtSlot A g + matrixAtSlot A h := rfl

theorem matrixAtSlot_sub (A : Finset ι) (g h : Tensor (WardJet ι)) :
    matrixAtSlot A (g - h) = matrixAtSlot A g - matrixAtSlot A h := rfl

omit [DecidableEq ι] in
theorem matrixAtSlot_neg (A : Finset ι) (g : Tensor (WardJet ι)) :
    matrixAtSlot A (-g) = -matrixAtSlot A g := rfl

theorem matrixAtSlot_smul (A : Finset ι) (f : WardJet ι) (g : Tensor (WardJet ι)) :
    matrixAtSlot A (f • g) = jetMatrixScale f (fun B => matrixAtSlot B g) A := by
  ext i j
  simp only [matrixAtSlot, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_apply,
    jetMatrixScale, Matrix.sum_apply, jetMul]

theorem matrixAtSlot_constant_smul (A : Finset ι) (z : ℂ) (g : Tensor (WardJet ι)) :
    matrixAtSlot A (constant (ι := ι) z • g) = z • matrixAtSlot A g := by
  ext i j
  simp only [matrixAtSlot, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, constant_mul_apply]

theorem eval_contract (A : Finset ι) (g h : Tensor (WardJet ι)) :
    contract g h A = jetTrace (fun B => matrixAtSlot B g) (fun B => matrixAtSlot B h) A := by
  simp only [contract_entries, sum_apply, jetTrace, mul_apply, matrixAtSlot, Matrix.of_apply]

theorem eval_traceAdjust (A : Finset ι) (half : ℂ) (g h T : Tensor (WardJet ι)) :
    matrixAtSlot A (traceAdjust (constant (ι := ι) half) g h T) =
      jetTraceAdjust half (fun B => matrixAtSlot B g) (fun B => matrixAtSlot B h)
        (fun B => matrixAtSlot B T) A := by
  simp only [traceAdjust, matrixAtSlot_sub, matrixAtSlot_smul, jetTraceAdjust, jetMatrixScale,
    constant_mul_apply, eval_contract]

theorem eval_box (k : ι → Four) (half : ℂ) (g h : JetTensor ι ℂ)
    (φ : WardJet ι) (A : Finset ι) :
    (momentumFrame k).box (matrixOfCoefficients h)
      ((momentumFrame k).connection (constant half) (matrixOfCoefficients g)
        (matrixOfCoefficients h)) φ A =
      jetBox (derivativeMultiplier k) h (jetChristoffel half (derivativeMultiplier k) g h) φ A := by
  simp only [WardFrame.box, jetBox, sum_apply, mul_apply, jetMul, sub_apply, momentumFrame_diff,
    eval_connection]
  simp only [jetD, momentumFrame_diff]
  rfl

theorem eval_metricEuler (k : ι → Four) (vertex α half : ℂ)
    (g h : JetTensor ι ℂ) (φ V : WardJet ι) (A : Finset ι) :
    matrixAtSlot A (constant (ι := ι) vertex •
      (momentumFrame k).metricEuler (constant α) (constant half) V (matrixOfCoefficients g)
        (matrixOfCoefficients h) φ) =
      (jetEuler vertex α half g h
        (jetRicci (derivativeMultiplier k) (jetChristoffel half (derivativeMultiplier k) g h))
        (jetGradProduct (derivativeMultiplier k) φ) V (fun _ => 0) A).1 := by
  have hR (B : Finset ι) : matrixAtSlot B ((momentumFrame k).ricci
      ((momentumFrame k).connection (constant half) (matrixOfCoefficients g)
        (matrixOfCoefficients h))) =
      jetRicci (derivativeMultiplier k) (jetChristoffel half (derivativeMultiplier k) g h) B :=
    Matrix.ext fun i j => eval_ricci k half g h i j B
  have hT (B : Finset ι) : matrixAtSlot B ((momentumFrame k).scalarGradient φ) =
      jetGradProduct (derivativeMultiplier k) φ B :=
    Matrix.ext fun i j => eval_scalarGradient k φ i j B
  have hn (J : Tensor (WardJet ι)) :
      constant (ι := ι) vertex • -(V • (matrixOfCoefficients h * J * matrixOfCoefficients h)) =
        V • (constant (ι := ι) vertex • (matrixOfCoefficients h * (-J) * matrixOfCoefficients h)) := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, smul_comm (constant vertex) V]
  unfold metricEuler
  rw [hn, matrixAtSlot_smul]
  simp only [traceAdjust_weighted_sub, neg_sub, neg_smul, jetEuler, matrixAtSlot_constant_smul,
    matrixAtSlot_mul, matrixAtSlot_sub, eval_traceAdjust, matrixAtSlot_ofCoefficients, hR, hT]
  simp only [sub_eq_add_neg, ← neg_smul, add_comm]

theorem eval_canonical_euler (k : ι → Four) (vertex α : ℂ) (u : Finset ι → Mode) (A : Finset ι) :
    let g := jetMetric vertex u
    let h := inverseMetricJet g
    let φ : WardJet ι := fun B => (u B).2
    let V : WardJet ι := volumeFactorJetWithHalf (2 : ℂ)⁻¹ (metricDeterminantJet g)
    let D := momentumFrame k
    (matrixAtSlot A (constant (ι := ι) vertex • D.metricEuler (constant α) (constant ((2 : ℂ)⁻¹)) V
      (matrixOfCoefficients g) (matrixOfCoefficients h) φ),
      (V * D.box (matrixOfCoefficients h) (D.connection (constant ((2 : ℂ)⁻¹))
        (matrixOfCoefficients g) (matrixOfCoefficients h)) φ) A) =
      jetEulerAt vertex α (2 : ℂ)⁻¹ 1 (derivativeMultiplier k) u A := by
  intro g h φ V D
  have hφ (B : Finset ι) : D.box (matrixOfCoefficients h) (D.connection (constant ((2 : ℂ)⁻¹))
        (matrixOfCoefficients g) (matrixOfCoefficients h)) φ B =
      jetBox (derivativeMultiplier k) h (jetChristoffel (2 : ℂ)⁻¹ (derivativeMultiplier k) g h) φ B :=
    eval_box k _ g h φ B
  apply Prod.ext
  · rw [show D = momentumFrame k from rfl, eval_metricEuler]
    simp only [jetEulerAt, one_smul, one_mul, jetEuler]
    rfl
  · rw [mul_apply]
    simp only [jetEulerAt, one_smul, one_mul, jetEuler, jetMul, hφ]
    rfl

end QG.Scalar.Scattering.WardJet
