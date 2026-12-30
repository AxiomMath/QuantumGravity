import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzMomentum
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzMetric
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzVolume
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzRicci
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzScalar

/-! Lorentz covariance of the unprojected Einstein–scalar tree. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- A coordinate change on the covariant part of a metric–scalar mode. -/
private def pullMode (Q : CTensor) : Mode →ₗ[ℂ] Mode where
  toFun u := (Qᵀ * u.1 * Q, u.2)
  map_add' u v := Prod.ext (by
    simp only [Prod.fst_add, Matrix.mul_add, Matrix.add_mul]) rfl
  map_smul' z u := Prod.ext (by
    simp only [Prod.smul_fst, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]) rfl

private theorem pullMode_apply (Q : CTensor) (u : Mode) :
    pullMode Q u = (Qᵀ * u.1 * Q, u.2) := rfl

omit [DecidableEq ι] [Fintype ι] in
private theorem pullJet_smul (Q : CTensor) (f : JetTensor ι ℂ) (z : ℂ) :
    (fun B => z • pullJet Q f B) = pullJet Q (fun B => z • f B) := by
  funext B
  simp only [pullJet, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype ι] in
private theorem curvatureData_transport (P Q : CTensor) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (half : ℂ) (d : Finset ι → Index → ℂ) (g h : JetTensor ι ℂ) (φ : Finset ι → ℂ) :
    let Γ := jetChristoffel half d g h
    let d' := pullDerivative Q d
    let Γ' := jetChristoffel half d' (pullJet Q g) (pushJet P h)
    jetRicci d' Γ' = pullJet Q (jetRicci d Γ) ∧
    jetGradProduct d' φ = pullJet Q (jetGradProduct d φ) ∧
    jetBox d' (pushJet P h) Γ' φ = jetBox d h Γ φ := by
  let Γ := jetChristoffel half d g h
  let Γ' := jetChristoffel half (pullDerivative Q d) (pullJet Q g) (pushJet P h)
  have he := gammaMatrix_transport P Q hQP half d g h
  exact ⟨funext (jetRicci_transport P Q hQP hPQ d Γ Γ' he),
    funext (jetGradProduct_transport Q d φ),
    funext (jetBox_transport P Q hQP d h φ Γ Γ' he)⟩

private theorem jetEulerAt_transport (P Q : CTensor) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta) (vertex α half phaseSquare : ℂ)
    (d : Finset ι → Index → ℂ) (u : Finset ι → Mode) (A : Finset ι) :
    jetEulerAt vertex α half phaseSquare (pullDerivative Q d) (fun B => pullMode Q (u B)) A =
      let e := jetEulerAt vertex α half phaseSquare d u A
      (P * e.1 * Pᵀ, e.2) := by
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  obtain ⟨hR, hT, hB⟩ := curvatureData_transport P Q hQP hPQ half d g h (fun B => (u B).2)
  simp only [jetEulerAt, pullMode_apply, jetMetric_transport Q hQ,
    inverseMetricJet_transport P Q hQP hPQ hQ, volumeFactorJet_transport Q hQ]
  change jetEuler vertex α half (pullJet Q g) (pushJet P h)
    (fun B => phaseSquare • jetRicci (pullDerivative Q d)
      (jetChristoffel half (pullDerivative Q d) (pullJet Q g) (pushJet P h)) B)
    (fun B => phaseSquare • jetGradProduct (pullDerivative Q d) (fun B => (u B).2) B) _ _ A = _
  rw [hR, hT, hB, pullJet_smul, pullJet_smul]
  exact jetEuler_transport P Q hQP _ _ _ _ _ _ _ _ _ A

private theorem jetLagrangianAt_transport (P Q : CTensor) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta) (vertex α half phaseSquare : ℂ)
    (d : Finset ι → Index → ℂ) (u : Finset ι → Mode) (A : Finset ι) :
    jetLagrangianAt vertex α half phaseSquare (pullDerivative Q d) (fun B => pullMode Q (u B)) A =
      jetLagrangianAt vertex α half phaseSquare d u A := by
  let g := jetMetric vertex u
  let h := inverseMetricJet g
  obtain ⟨hR, hT, _⟩ := curvatureData_transport P Q hQP hPQ half d g h (fun B => (u B).2)
  simp only [jetLagrangianAt, pullMode_apply, jetMetric_transport Q hQ,
    inverseMetricJet_transport P Q hQP hPQ hQ, volumeFactorJet_transport Q hQ]
  change jetLagrangian α half (pushJet P h)
    (fun B => phaseSquare • jetRicci (pullDerivative Q d)
      (jetChristoffel half (pullDerivative Q d) (pullJet Q g) (pushJet P h)) B)
    (fun B => phaseSquare • jetGradProduct (pullDerivative Q d) (fun B => (u B).2) B) _ A = _
  rw [hR, hT, pullJet_smul, pullJet_smul]
  exact jetLagrangian_transport P Q hQP _ _ _ _ _ _ A

private theorem jetPartialTree_transport (P Q : CTensor) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta) (vertex α half phaseSquare : ℂ)
    (d : Finset ι → Index → ℂ) (w : Finset ι → ℂ) (u : ι → Mode) (n : ℕ) :
    jetPartialTree vertex α half phaseSquare (pullDerivative Q d) w (fun i => pullMode Q (u i)) n =
      fun A => pullMode Q (jetPartialTree vertex α half phaseSquare d w u n A) := by
  induction n with
  | zero =>
    funext A
    simp only [jetPartialTree, jetSeed, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      split
      · rfl
      · rw [map_zero]
  | succ n ih =>
    funext A
    simp only [jetPartialTree, ih, map_add]
    have he := jetEulerAt_transport P Q hQP hPQ hQ vertex α half phaseSquare d
      (jetPartialTree vertex α half phaseSquare d w u n) A
    by_cases hc : A.card = n + 2
    · simp only [hc, ite_true]
      rw [he, jetDeDonder_transport P Q hQP hQ]
      rfl
    · simp only [hc, ite_false, map_zero]

private theorem jetTree_transport (P Q : CTensor) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (hQ : Qᵀ * metricEta * Q = metricEta) (vertex α half phaseSquare : ℂ)
    (d : Finset ι → Index → ℂ) (w : Finset ι → ℂ) (u : ι → Mode) :
    jetTree vertex α half phaseSquare (pullDerivative Q d) w (fun i => pullMode Q (u i)) =
      jetTree vertex α half phaseSquare d w u := by
  simp only [jetTree, jetPartialTree_transport P Q hQP hPQ hQ, jetLagrangianAt_transport P Q hQP hPQ hQ]

/-- The canonical finite tree is invariant when all signed momenta and
covariant tensor modes are transported by the same Lorentz map. -/
theorem tree_lorentz (L : Lorentz) (c : Constants) (k : ι → Four) (u : ι → Mode) :
    tree c (fun i => L.L (k i)) (fun i => lorentzMode L (u i)) = tree c k u := by
  let P := lorentzMatrix L
  let Q := lorentzInverseMatrix L
  have hd : derivativeMultiplier (fun i => L.L (k i)) =
      pullDerivative Q (derivativeMultiplier k) :=
    funext fun A => funext (derivativeMultiplier_lorentz L k A)
  simp only [tree_eq_jetTree, hd, squareMass_lorentz]
  exact jetTree_transport P Q (lorentzInverseMatrix_mul_forward L) (lorentzMatrix_mul_inverse L)
    (lorentzInverseMatrix_metric L) _ _ _ _ _ _ u

end QG.Scalar.Scattering
