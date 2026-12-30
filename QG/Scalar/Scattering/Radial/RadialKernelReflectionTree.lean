import QG.Scalar.Scattering.Collision.Mixed.ScalarParity
import QG.Scalar.Scattering.Trees.Vertices.Reality
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentz
import QG.Scalar.Scattering.Reserves.ReserveMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! Scalar sign and spatial reversal of the finite tree with physical external modes. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Binding.RowSign (weight)

open private scalarReflection componentSign componentSign_nonzero componentSign_basisMode
  from QG.Scalar.Scattering.Collision.Mixed.ScalarParity
open private pullMode pullMode_apply jetTree_transport from QG.Scalar.Scattering.Trees.Vertices.TreeLorentz
open private reverseFour from QG.Scalar.Scattering.Reserves.ReserveMate
open private weight_conj from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

theorem radialWeight_conj {n : ℕ} (i : Spins n) : conj (weight i) = weight i :=
  weight_conj i

private theorem weight_eq_product {n : ℕ} (i : Spins n) :
    weight i = ((∏ a, componentSign (i a) : ℝ) : ℂ) := by
  rw [weight, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases h : i a = sc <;> simp [componentSign, h]

theorem radialTree_sign (c : Constants) {r s : ℕ} (p : Shell r) (q : Shell s)
    (i : Spins r) (j : Spins s) :
    (weight i * weight j) * treeEntry c p q i j = treeEntry c p q i j := by
  let k := signedLegs p q
  let u : PairIndex r s → Mode :=
    Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b))
  let d : PairIndex r s → ℝ := Sum.elim (componentSign ∘ i) (componentSign ∘ j)
  have hd (a : PairIndex r s) : d a ≠ 0 := by
    cases a <;> apply componentSign_nonzero
  have hu : (fun a => d a • u a) = scalarReflection ∘ u := by
    funext a
    cases a <;> apply componentSign_basisMode
  have h := tree_diagonal c k u d hd
  rw [hu, tree_scalarReflection, Fintype.prod_sum_type] at h
  rw [weight_eq_product, weight_eq_product, ← Complex.ofReal_mul]
  exact h.symm

private theorem reverse_sum {ι : Type} (k : ι → Four) (A : Finset ι) :
    (∑ a ∈ A, reverseFour (k a)) = reverseFour (∑ a ∈ A, k a) := by
  apply Prod.ext <;> simp [reverseFour, Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]

theorem radialMinkowski_reverse (P q : Four) :
    minkowski (reverseFour P) (reverseFour q) = minkowski P q := by
  simp [minkowski, reverseFour]

private theorem squareMass_reverse {ι : Type} (k : ι → Four) (A : Finset ι) :
    squareMass (fun a => reverseFour (k a)) A = squareMass k A := by
  rw [squareMass, reverse_sum, radialMinkowski_reverse]
  rfl

private def spatialSign (i : Index) : ℂ := if i = 0 then 1 else -1

private def spatialMatrix : CTensor := Matrix.diagonal spatialSign

private theorem spatialMatrix_sq : spatialMatrix * spatialMatrix = 1 := by
  rw [spatialMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [spatialSign, hi]

private theorem spatialMatrix_metric :
    spatialMatrixᵀ * (metricEta : CTensor) * spatialMatrix = metricEta := by
  rw [spatialMatrix, Matrix.diagonal_transpose, metricEta,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [spatialSign, hi]

private theorem derivativeMultiplier_reverse {ι : Type} (k : ι → Four) :
    derivativeMultiplier (fun a => reverseFour (k a)) =
      pullDerivative spatialMatrix (derivativeMultiplier k) := by
  funext A i
  simp only [derivativeMultiplier, reverse_sum, pullDerivative, spatialMatrix,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let P := ∑ a ∈ A, k a
  change Complex.I * (minkowski (reverseFour P) (unit4 i) : ℂ) =
    spatialSign i * (Complex.I * (minkowski P (unit4 i) : ℂ))
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [unit4, minkowski, reverseFour, spatialSign]
  · simp [unit4, minkowski, reverseFour, spatialSign, Fin.succ_ne_zero]

theorem radialTTproject_neg (k : Space3) (T : Mat3) : TTproject (-k) T = TTproject k T := by
  have h : Project (-k) = Project k := by
    ext i j
    simp [Project, PiLp.neg_apply]
  simp only [TTproject, h]

private theorem basisMode_neg (k : Space3) (a : Component) :
    basisMode (-k) a = basisMode k a := by
  rcases a with ⟨i,j⟩ | b
  · simp only [basisMode, radialTTproject_neg]
  · rfl

private theorem pull_spatialPolarization (T : Mat3) :
    pullMode spatialMatrix (spatialPolarization T) = spatialPolarization T := by
  rw [pullMode_apply, spatialMatrix, Matrix.diagonal_transpose]
  refine Prod.ext ?_ rfl
  apply Matrix.ext
  intro i j
  change (Matrix.diagonal spatialSign * (spatialPolarization T).1 *
    Matrix.diagonal spatialSign) i j = (spatialPolarization T).1 i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [spatialPolarization, spatialSign, Fin.succ_ne_zero]

private theorem pull_basisMode (k : Space3) (a : Component) :
    pullMode spatialMatrix (basisMode k a) = basisMode k a := by
  rcases a with ⟨i,j⟩ | b
  · exact pull_spatialPolarization _
  · simp [basisMode, scalarMode, pullMode_apply]

theorem radialNull_neg (k : Space3) : nullVec (-k) = reverseFour (nullVec k) := by
  simp [nullVec, reverseFour]

private theorem signedLegs_neg {r s : ℕ} (p : Shell r) (q : Shell s) :
    signedLegs (-p) (-q) = fun a => reverseFour (signedLegs p q a) := by
  funext a
  rcases a with a | b
  · exact radialNull_neg (p a)
  · change -nullVec (-(q b)) = reverseFour (-nullVec (q b))
    rw [radialNull_neg]
    rfl

theorem radialSquareMass_neg {r s : ℕ} (p : Shell r) (q : Shell s)
    (B : Finset (PairIndex r s)) :
    squareMass (signedLegs (-p) (-q)) B = squareMass (signedLegs p q) B := by
  rw [signedLegs_neg, squareMass_reverse]

set_option maxHeartbeats 800000 in
theorem radialTree_reverse (c : Constants) {r s : ℕ} (p : Shell r) (q : Shell s)
    (i : Spins r) (j : Spins s) :
    treeEntry c (-p) (-q) i j = conj (treeEntry c p q i j) := by
  rw [treeEntry_real]
  let u : PairIndex r s → Mode :=
    Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b))
  have hu :
      Sum.elim (fun a => basisMode ((-p) a) (i a)) (fun b => basisMode ((-q) b) (j b)) =
        fun a => pullMode spatialMatrix (u a) := by
    funext a
    rcases a with a | b
    · exact (basisMode_neg (p a) (i a)).trans (pull_basisMode (p a) (i a)).symm
    · exact (basisMode_neg (q b) (j b)).trans (pull_basisMode (q b) (j b)).symm
  unfold treeEntry
  rw [hu]
  rw [tree_eq_jetTree, tree_eq_jetTree, signedLegs_neg, derivativeMultiplier_reverse]
  simp only [squareMass_reverse]
  exact jetTree_transport spatialMatrix spatialMatrix spatialMatrix_sq spatialMatrix_sq
    spatialMatrix_metric _ _ _ _ _ _ u

end QG.Scalar.Scattering
