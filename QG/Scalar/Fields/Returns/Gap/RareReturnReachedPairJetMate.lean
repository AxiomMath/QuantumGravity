import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairInstalled

noncomputable section

open Filter
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Fields

open ScalarModel Boson
open private connectionNumerator connectionJet connectionDerivativeJet from QG.Boson.Symbol.Curvature
open private cubicJet_line_derivative from QG.Boson.Symbol.CubicJet

private abbrev conjugateMatrix (A : MetricMatrix) : MetricMatrix := (starRingEnd ℂ).mapMatrix A

private theorem conjugateMatrix_inv (A : MetricMatrix) :
    conjugateMatrix A⁻¹ = (conjugateMatrix A)⁻¹ := by
  simp only [conjugateMatrix, Matrix.inv_def, Ring.inverse_eq_inv,
    RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _), map_inv₀,
    RingHom.map_det]
  congr 1
  exact (starRingEnd ℂ).map_adjugate A

private theorem connectionJet_conj (B : MetricMatrix) (D : MetricFirst) (a i j : Axis) :
    connectionJet (conjugateMatrix B) (fun d => conjugateMatrix (D d)) a i j =
      conj (connectionJet B D a i j) := by
  simp only [connectionJet, connectionNumerator, conjugateMatrix, RingHom.mapMatrix_apply,
    Matrix.map_apply, map_div₀, map_ofNat, map_sum, map_mul, map_sub, map_add]

private theorem connectionDerivativeJet_conj (B : MetricMatrix) (D : MetricFirst)
    (DD : MetricSecond) (d a i j : Axis) :
    connectionDerivativeJet (conjugateMatrix B) (fun e => conjugateMatrix (D e))
        (fun e f => conjugateMatrix (DD e f)) d a i j =
      conj (connectionDerivativeJet B D DD d a i j) := by
  simp only [connectionDerivativeJet, connectionNumerator, Matrix.neg_apply, Matrix.mul_apply,
    conjugateMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, map_div₀, map_ofNat,
    map_sum, map_mul, map_sub, map_add, map_neg]

private theorem curvatureJet_conj (A : MetricMatrix) (D : MetricFirst) (DD : MetricSecond)
    (h : A.det.arg ≠ Real.pi) :
    curvatureJet (conjugateMatrix A) (fun e => conjugateMatrix (D e))
        (fun e f => conjugateMatrix (DD e f)) = conj (curvatureJet A D DD) := by
  have hdet : (conjugateMatrix A).det = conj A.det := ((starRingEnd ℂ).map_det A).symm
  have hpow : (conj A.det) ^ (1 / 2 : ℂ) = conj (A.det ^ (1 / 2 : ℂ)) := by
    rw [Complex.conj_cpow _ _ h, map_div₀, map_one, map_ofNat]
  simp only [curvatureJet, hdet, hpow, ← conjugateMatrix_inv, connectionJet_conj,
    connectionDerivativeJet_conj, map_mul, map_sum, map_add, map_sub]
  rfl

/-- On reversal of all momenta the metric and its spatial derivatives
conjugate. The momentum entry of a normalized leg acquires an extra
minus sign, which occurs twice in the kinetic trace. -/
private def jetMate (z : CubicJet) : CubicJet :=
  (conjugateMatrix z.1, (fun d => conjugateMatrix (z.2.1 d)),
    (fun e d => conjugateMatrix (z.2.2.1 e d)), -conjugateMatrix z.2.2.2)

private theorem jetMate_real_smul (t : ℝ) (z : CubicJet) :
    jetMate ((t : ℂ) • z) = (t : ℂ) • jetMate z := by
  ext <;> simp [jetMate, conjugateMatrix, Complex.conj_ofReal, Prod.smul_fst, Prod.smul_snd]

private theorem jetMate_sum {J : Type*} (A : Finset J) (f : J → CubicJet) :
    jetMate (∑ j ∈ A, f j) = ∑ j ∈ A, jetMate (f j) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    ext <;> simp [jetMate, conjugateMatrix]
  | insert j A hj hA =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← hA]
    ext <;> simp [jetMate, conjugateMatrix]
    ac_rfl

private theorem trace_jetMate (z : CubicJet) :
    ((jetMate z).1 * (jetMate z).2.2.2 * (jetMate z).2.2.2).trace =
      conj ((z.1 * z.2.2.2 * z.2.2.2).trace) := by
  simp only [jetMate, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjugateMatrix,
    RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_mul]

private theorem cubicJetFun_mate (z : CubicJet) (h : (1 + z.1).det.arg ≠ Real.pi) :
    cubicJetFun (jetMate z) = conj (cubicJetFun z) := by
  have hA : 1 + (jetMate z).1 = conjugateMatrix (1 + z.1) := by
    ext i j
    simp [jetMate, conjugateMatrix, Matrix.one_apply]
  unfold cubicJetFun
  rw [trace_jetMate, hA, map_sub, map_mul, map_ofNat]
  change _ - 2 * curvatureJet (conjugateMatrix (1 + z.1))
    (fun e => conjugateMatrix (z.2.1 e)) (fun e d => conjugateMatrix (z.2.2.1 e d)) = _
  rw [curvatureJet_conj _ _ _ h]

private theorem cubicJet_diagonal_mate (z : CubicJet) :
    cubicJetDifferential (fun _ => jetMate z) = conj (cubicJetDifferential (fun _ => z)) := by
  let f (t : ℝ) := cubicJetFun ((t : ℂ) • z)
  have hdet : AnalyticAt ℝ (fun t : ℝ => (1 + ((t : ℂ) • z).1).det) 0 := by
    apply analytic_matrix_det
    intro i j
    simp only [Matrix.add_apply, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt 0).mul analyticAt_const)
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < ((1 + ((t : ℂ) • z).1).det).re := by
    have hcont : ContinuousAt (fun t : ℝ => ((1 + ((t : ℂ) • z).1).det).re) 0 :=
      Complex.continuous_re.continuousAt.comp hdet.continuousAt
    exact (tendsto_order.1 hcont).1 0 (by simp)
  have he : (fun t : ℝ => cubicJetFun ((t : ℂ) • jetMate z)) =ᶠ[𝓝 0]
      Complex.conjCLE ∘ f := by
    filter_upwards [hpos] with t ht
    rw [← jetMate_real_smul]
    exact cubicJetFun_mate _ (fun h => (Complex.arg_eq_pi_iff.mp h).1.not_gt ht)
  rw [← cubicJet_line_derivative, ← cubicJet_line_derivative, he.iteratedDeriv_eq 3,
    iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    Complex.conjCLE.iteratedFDeriv_comp_left]
  rfl

theorem rareReturn_reachedPair_tensorSplitJet_mate (z : Fin 3 → CubicJet) :
    symmetrizedTrilinear cubicJetDifferential (fun j => jetMate (z j)) =
      conj (symmetrizedTrilinear cubicJetDifferential z) := by
  erw [← cube_alternating cubicJetDifferential (fun j => jetMate (z j)),
    ← cube_alternating cubicJetDifferential z]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, ← jetMate_sum]
  exact Finset.sum_congr rfl fun A _ => congrArg ((-1 : ℂ) ^ (3 - A.card) * ·)
    (cubicJet_diagonal_mate (∑ j ∈ A, z j))

end QG.Scalar.Fields
