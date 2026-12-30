import QG.Scalar.Scattering.Trees.Vertices.WardPullback
import QG.Scalar.Scattering.Trees.Vertices.WardJetGeometry

/-! Coordinate covariance and finite coefficients of the Einstein–scalar density. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

namespace WardFrame

variable {R : Type} [CommRing R] (D : WardFrame R)

def contract (H T : Tensor R) : R := (Hᵀ * T).trace

theorem contract_entries (H T : Tensor R) : contract H T = ∑ i, ∑ j, H i j * T i j := by
  simp only [contract, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

def scalarGradient (φ : R) : Tensor R := Matrix.of fun i j => D.diff i φ * D.diff j φ

def density (α half : R) (g h : Tensor R) (φ V : R) : R :=
  V * contract h (α • D.ricci (D.connection half g h) - half • D.scalarGradient φ)

namespace CoordinateChange

variable {D} (C : CoordinateChange D)

theorem pull_contract (h T : Tensor R) :
    contract (C.pullInverse h) (C.pullTensor T) = C.pull (contract h T) := by
  let J := C.jacobian
  let K := C.inverse
  let H := h.map C.pull
  let U := T.map C.pull
  have hJK : Kᵀ * Jᵀ = 1 := by
    simpa [J, K, Matrix.transpose_mul] using congrArg Matrix.transpose C.right_inv
  have htr : (Hᵀ * U).trace = C.pull (contract h T) := by
    simp only [H, U, contract, Matrix.trace, Matrix.diag, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  change ((K * H * Kᵀ)ᵀ * (Jᵀ * U * J)).trace = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← htr]
  have he : K * (Hᵀ * Kᵀ) * (Jᵀ * U * J) = K * Hᵀ * (Kᵀ * Jᵀ) * U * J := by noncomm_ring
  rw [he, hJK, mul_one, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  change ((J * K) * Hᵀ * U).trace = _
  rw [show J * K = 1 from C.right_inv, one_mul]

theorem pull_scalarGradient (φ : R) : D.scalarGradient (C.pull φ) = C.pullTensor (D.scalarGradient φ) := by
  ext i j
  simp only [scalarGradient, Matrix.of_apply, pullTensor, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, map_mul, C.chain, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem pullTensor_weighted_sub (x y : R) (G H : Tensor R) :
    C.pullTensor (x • G - y • H) = C.pull x • C.pullTensor G - C.pull y • C.pullTensor H := by
  have ha (x : R) (G : Tensor R) : (x • G).map C.pull = C.pull x • G.map C.pull := by
    ext a b
    simp
  have hb (G H : Tensor R) : (G - H).map C.pull = G.map C.pull - H.map C.pull := by
    ext a b
    simp
  simp only [pullTensor, hb, ha, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem pull_density (α half : R) (hα : C.pull α = α) (hhalf' : C.pull half = half)
    (hhalf : half + half = 1) {g h : Tensor R} (hs : gᵀ = g)
    (ihg : h * g = 1) (igh : g * h = 1) (φ V : R) :
    D.density α half (C.pullTensor g) (C.pullInverse h) (C.pull φ) (C.jacobian.det * C.pull V) =
      C.jacobian.det * C.pull (D.density α half g h φ V) := by
  have hΓ : D.connection half (C.pullTensor g) (C.pullInverse h) =
      C.pullConnection (D.connection half g h) :=
    (funext (C.pull_connection_eq half hhalf hs ihg igh)).symm
  have hweight := C.pullTensor_weighted_sub α half
    (D.ricci (D.connection half g h)) (D.scalarGradient φ)
  rw [hα, hhalf'] at hweight
  unfold density
  rw [hΓ, C.ricci_pullback, C.pull_scalarGradient, ← hweight, C.pull_contract, map_mul, mul_assoc]

end CoordinateChange
end WardFrame

namespace WardJet

variable {ι : Type} [DecidableEq ι]

theorem canonical_derivativeMultiplier (k : ι → Four) (A : Finset ι) (i : Index) :
    (∑ a ∈ A, derivativeMultiplier k {a} i) = derivativeMultiplier k A i := by
  have hm (p q X : Four) : minkowski (p + q) X = minkowski p X + minkowski q X := by
    simp only [minkowski, Prod.fst_add, Prod.snd_add, inner_add_left]
    ring
  induction A using Finset.induction_on with
  | empty => simp [derivativeMultiplier, minkowski]
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha, ih]
    simp [derivativeMultiplier, Finset.sum_insert ha, hm, mul_add]

def momentumFrame (k : ι → Four) : WardFrame (WardJet ι) := wardJetFrame (fun a => derivativeMultiplier k {a})

theorem momentumFrame_diff (k : ι → Four) (i : Index) (f : WardJet ι) (A : Finset ι) :
    (momentumFrame k).diff i f A = jetD (derivativeMultiplier k) i f A := by
  change (∑ a ∈ A, derivativeMultiplier k {a} i) * f A = _
  rw [canonical_derivativeMultiplier]
  rfl

theorem eval_connection (k : ι → Four) (c : ℂ) (g h : JetTensor ι ℂ) (a i j : Index) (A : Finset ι) :
    (momentumFrame k).connection (constant c) (matrixOfCoefficients g) (matrixOfCoefficients h) i a j A =
      jetChristoffel c (derivativeMultiplier k) g h a i j A := by
  simp only [WardFrame.connection, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, jetChristoffel]
  rw [sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_left_comm, constant_mul_apply]
  congr 1
  simp only [mul_apply, jetMul, add_apply, sub_apply, momentumFrame_diff]
  rfl

theorem eval_ricci (k : ι → Four) (c : ℂ) (g h : JetTensor ι ℂ) (i j : Index) (A : Finset ι) :
    (momentumFrame k).ricci ((momentumFrame k).connection (constant c)
      (matrixOfCoefficients g) (matrixOfCoefficients h)) i j A =
      jetRicci (derivativeMultiplier k) (jetChristoffel c (derivativeMultiplier k) g h) A i j := by
  simp only [WardFrame.ricci, Matrix.of_apply, sum_apply, WardFrame.curvature, Matrix.add_apply,
    Matrix.sub_apply, WardFrame.dMat_apply, Matrix.mul_apply, sub_apply, add_apply, momentumFrame_diff,
    eval_connection, mul_apply, jetMul, jetRicci, jetD]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [Finset.sum_sub_distrib]
  abel

theorem eval_scalarGradient (k : ι → Four) (φ : WardJet ι) (i j : Index) (A : Finset ι) :
    (momentumFrame k).scalarGradient φ i j A = jetGradProduct (derivativeMultiplier k) φ A i j := by
  simp only [WardFrame.scalarGradient, Matrix.of_apply, mul_apply, jetMul, momentumFrame_diff, jetGradProduct]

theorem eval_density (k : ι → Four) (α half : ℂ) (g h : JetTensor ι ℂ)
    (φ V : WardJet ι) (A : Finset ι) :
    (momentumFrame k).density (constant α) (constant half) (matrixOfCoefficients g)
      (matrixOfCoefficients h) φ V A =
      jetLagrangian α half h (jetRicci (derivativeMultiplier k) (jetChristoffel half (derivativeMultiplier k) g h))
        (jetGradProduct (derivativeMultiplier k) φ) V A := by
  simp only [WardFrame.density, WardFrame.contract_entries, jetLagrangian]
  rw [mul_apply]
  unfold jetMul
  apply Finset.sum_congr rfl
  intro B _
  congr 1
  simp only [sum_apply, jetTrace, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_apply]
  simp only [jetMul, sub_apply, constant_mul_apply, eval_ricci, eval_scalarGradient,
    ]
  rfl

theorem eval_canonical_density (k : ι → Four) (vertex α : ℂ) (u : Finset ι → Mode) (A : Finset ι) :
    let g := jetMetric vertex u
    let h := inverseMetricJet g
    let φ : WardJet ι := fun B => (u B).2
    let V : WardJet ι := volumeFactorJetWithHalf (2 : ℂ)⁻¹ (metricDeterminantJet g)
    (momentumFrame k).density (constant α) (constant ((2 : ℂ)⁻¹)) (matrixOfCoefficients g)
      (matrixOfCoefficients h) φ V A =
      jetLagrangianAt vertex α (2 : ℂ)⁻¹ 1 (derivativeMultiplier k) u A := by
  intro g h φ V
  rw [eval_density]
  simp only [jetLagrangianAt, one_smul]
  rfl

end WardJet
end QG.Scalar.Scattering
