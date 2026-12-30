import QG.Scalar.Scattering.Trees.Vertices.TreePairCurvature

/-! Contracted Bianchi and Ricci symmetry at the quadratic coefficient. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

macro "normalize_pair_indices" hH:ident hK:ident : tactic =>
  `(tactic| simp only [sum_ward_indices, wardSign_indices.1, wardSign_indices.2.1,
    wardSign_indices.2.2.1, wardSign_indices.2.2.2, neg_one_mul, one_mul, mul_one,
    mul_neg, ($hH 1 0), ($hH 2 0), ($hH 2 1), ($hH 3 0), ($hH 3 1), ($hH 3 2),
    ($hK 1 0), ($hK 2 0), ($hK 2 1), ($hK 3 0), ($hK 3 1), ($hK 3 2)])

private theorem ward_index_cases (j : Index) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem quadraticRicci_symm (p q : Index → ℂ) (H K : CTensor)
    (hH : ∀ i j, H i j = H j i) (hK : ∀ i j, K i j = K j i) (i j : Index) :
    quadraticRicci p q H K i j = quadraticRicci p q H K j i := by
  rcases ward_index_cases i with rfl | rfl | rfl | rfl <;>
    rcases ward_index_cases j with rfl | rfl | rfl | rfl <;> first | rfl | skip
  all_goals
    simp only [quadraticRicci, quadraticConnection, pairConnection, Matrix.of_apply]
    normalize_pair_indices hH hK
    ring1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem quadraticRicci_contracted_bianchi (p q : Index → ℂ) (H K : CTensor)
    (hH : ∀ i j, H i j = H j i) (hK : ∀ i j, K i j = K j i) (j : Index) :
    flatDivergence (fun i => p i + q i) (flatTraceReverse (quadraticRicci p q H K)) j =
      quadraticBianchiTerm p q H K j + quadraticBianchiTerm q p K H j := by
  rw [show flatDivergence (fun i => p i + q i) (flatTraceReverse (quadraticRicci p q H K)) j =
      flatDivergence (fun i => p i + q i) (quadraticRicci p q H K) j -
        (2 : ℂ)⁻¹ * flatTrace (quadraticRicci p q H K) * (p j + q j) by
    simp only [flatTraceReverse, flatDivergence_sub, flatDivergence_smul, flatDivergence_eta]]
  rcases ward_index_cases j with rfl | rfl | rfl | rfl <;>
    simp only [flatDivergence, flatTrace, quadraticRicci, quadraticConnection,
      pairConnection, Matrix.of_apply, quadraticBianchiTerm, linearRicciSymbol,
      flatRaise_apply, waveSquare] <;>
    normalize_pair_indices hH hK <;> ring1

end QG.Scalar.Scattering
